/- UNTRUSTED. A frugal, resumable front end for one Lean file.

   frugal <file.lean> [-o out.olean] [-i out.ilean] [-c out.c] [--setup setup.json] [-D name=value]... [--module Name]

It takes `lean`'s own command line, so Lake can call it where it calls `lean` (through a wrapper that starts it
again while it exits with 75). The budget comes from the environment: FRUGAL_MAX_MB (pause once this process holds
that much; writing the state can double it, so set it to well under half of what must not be passed; default
3000), FRUGAL_MAX_COMMANDS (default: no limit), FRUGAL_STATE (where the state links go; default <out.olean>.state).

Long tactic scripts are cut into segments (see "A tactic script, run as a plain loop and cut into segments"):
FRUGAL_CUT_STEPS (steps of a declaration's outermost tactic block before a cut; default 2000; 0 = never cut, and
then this program does exactly what it did before cuts existed), FRUGAL_CUT_MIN_REST (do not cut with fewer steps
left; default a quarter of FRUGAL_CUT_STEPS), FRUGAL_MAX_PIECES (pause after this many segments in one process;
default: no limit), FRUGAL_CUT_KERNEL=0 (do not have the kernel check each segment as it is made),
FRUGAL_CUT_DEFS=1 (also cut proofs that sit inside definitions and instances; by default only theorems are
cut, so that every definition is exactly what stock Lean makes), FRUGAL_CUT_LOG=1 (say on stderr where each cut
was made and what each segment cost).

One enormous term (see "A large term, elaborated in a scope of its own" and "A large bracketed term, parsed only
when the elaborator reaches it"); both off by default, and then nothing of it is installed:
FRUGAL_TERM_BYTES=n (a term whose source text is at least n bytes and whose expected type is known and closed is
elaborated in a nested scope; inside the body of a theorem a proof becomes an auxiliary theorem
`<decl>._term_<k>`), FRUGAL_LAZY_BYTES=n (the parser skips every `( … )` and `⟨ … ⟩` of at least n bytes; it is
parsed when the elaborator reaches it; use it together with FRUGAL_TERM_BYTES, at the same value or larger),
FRUGAL_TERM_LOG=1 (say where each scope was made or abandoned), FRUGAL_SPLIT=1 (with FRUGAL_ROLL=1 and no window:
a command still running when the process, with the write of what it made (FRUGAL_WRITE_FACTOR, 5, times what it
made), would pass FRUGAL_MAX_MB is stopped after a finished piece, its pieces are
written as a part, and the next process reads the command with those pieces replaced by their names: see "A
command split across processes"; FRUGAL_SPLIT_PIECES=n stops after n pieces instead, for tests), FRUGAL_STMT_BYTES=n (a proposition of at least n
bytes of source inside a theorem's statement, finished in a scope, becomes a reducible definition
`<decl>._stmt_<k> : Prop` and the statement names it: see "A statement in pieces"; 0 = never, the default). A command that reports an error while either is
on is run again without them, so messages are the ones stock gives.

Lean's own front end keeps something for every command it has seen, so a file's memory grows with its length,
and a file is compiled by one process from start to end. This front end:
  * runs one command at a time and keeps only the environment and the scopes;
  * past its budget writes everything the next command needs to the state files and exits with 75;
  * started again with the same arguments, maps that state back in and carries on in a fresh process;
  * at the end of the file writes the ordinary compiled module and exits with 0.
The state travels with the same mechanism as Lean's own experimental `--incr-save` / `--incr-load`
(`CompactedRegion.save` relative to the imported modules, then the initializers are run again).
What it writes is an ordinary compiled module; the kernels check its declarations afterwards as always. -/
import Lean
open Lean Elab

/-- The rest of a tactic script that was cut off a declaration: to be elaborated on its own, later, possibly by
another process. Plain data only (it travels in the state links). -/
structure Piece where
  /-- the placeholder `axiom <decl>._cut_<k> : ∀ kept hypotheses, goal` that closed the goal at the cut -/
  axName     : Name
  /-- the declaration the script belongs to (further cuts of this piece are named after it) -/
  declName   : Name
  /-- how many hypotheses the statement binds (`∀` and `let` alike) -/
  arity      : Nat
  /-- the WHOLE top-level script (tactics at even positions); one shared object, never copied per piece -/
  steps      : Array Syntax
  /-- index in `steps` of this piece's first step -/
  start      : Nat
  /-- identifier (and every dotted prefix of it) ↦ index of the last step that mentions it; made once per script -/
  lastUse    : Std.HashMap Name Nat
  -- the elaboration context at the cut
  opts       : Options
  ns         : Name
  openDecls  : List OpenDecl
  levelNames : List Name

/-- A command whose declaration was cut and whose pieces are not all elaborated yet. -/
structure Pending where
  /-- the state before the command, to compile it again without cuts if a piece fails -/
  preCmd    : Command.State
  preParser : Parser.ModuleParserState
  queue     : Array Piece
  /-- `values.size` before this command -/
  valuesAt  : Nat
  /-- the cut names of this command, in the order they were made -/
  cuts      : Array Name
  /-- the command's own messages, printed once its pieces are in (dropped if it is compiled again) -/
  held      : Array String

structure Saved where
  cmdState    : Command.State
  parserState : Parser.ModuleParserState
  done        : Nat
  initModIdxs : Array Nat
  errors      : Bool := false
  /-- the proofs of the pieces elaborated so far: `<decl>._cut_<k>` ↦ closed value -/
  values      : Array (Name × Expr) := #[]
  pending     : Option Pending := none
  nextCut     : Nat := 0
  /-- the last command of the file has been run (only its pieces may be left) -/
  finished    : Bool := false
  /-- declarations compiled again without cuts so far (for the closing line only) -/
  redone      : Nat := 0
  /-- a hash of the source text this state was made from: a state is never carried on with another text -/
  source      : UInt64 := 0
  /-- see `Drive.localDepth` -/
  localDepth  : Option Nat := none

/-- The imported modules' files, grouped per module in the order their parts must be mapped (as Lean does it). -/
def groupRegions (paths : Array System.FilePath) : Array ModuleArtifacts := Id.run do
  let mut order : Array String := #[]
  let mut byBase : Std.HashMap String ModuleArtifacts := {}
  for p in paths do
    let (base, upd) : String × (ModuleArtifacts → ModuleArtifacts) :=
      match p.extension with
      | some "server"  => (p.withExtension "" |>.toString, fun a => { a with oleanServer? := p })
      | some "private" => (p.withExtension "" |>.toString, fun a => { a with oleanPrivate? := p })
      | some "ir"      => (p.withExtension "olean" |>.toString, fun a => { a with ir? := p })
      | some "sig"     => (p.withExtension "" |>.withExtension "olean" |>.toString, fun a => { a with irSig? := p })
      | _              => (p.toString, fun a => { a with olean? := p })
    unless byBase.contains base do
      order := order.push base
    byBase := byBase.insert base (upd (byBase.getD base {}))
  return order.map (byBase[·]!)

unsafe def mapRegions (arts : Array ModuleArtifacts) : IO (Array CompactedRegion) := do
  let mut all : Array CompactedRegion := #[]
  for a in arts do
    let mut oleanRegions : Array CompactedRegion := #[]
    for part in a.oleanParts do
      let (_, region) ← CompactedRegion.read (α := ModuleData) part oleanRegions
      oleanRegions := oleanRegions.push region
    let mut irRegions : Array CompactedRegion := #[]
    for part in a.irParts do
      let (_, region) ← CompactedRegion.read (α := ModuleData) part irRegions
      irRegions := irRegions.push region
    all := all ++ oleanRegions ++ irRegions
  return all

/- The state is a chain of files: <state>.1, <state>.2, ... Each holds only what is new since the one before
   and points into the earlier ones (and into the imported modules) instead of repeating them: Lean's saver
   cannot reliably write out again an object that itself came from a mapped file, and a chain also keeps the
   total written linear in the length of the file. <state>.deps lists the imported modules' files; <state>.n is
   the number of links. -/
def link (file : System.FilePath) (g : Nat) : System.FilePath := file.addExtension (toString g)

/-- The base address a compacted file (`.olean`, a state link) is laid out for: the little-endian word at byte 0x50
of its header, after "olean", the format version and flags, the Lean version (33 bytes) and the build hash
(40 bytes). Every pointer inside the file is relative to it, and a file loaded beside others must not claim an
address range any of them claims. -/
def headerBase (p : System.FilePath) : IO UInt64 := do
  let h ← IO.FS.Handle.mk p .read
  let b ← h.read 0x58
  unless b.size == 0x58 && b.extract 0 5 == "olean".toUTF8 do
    throw <| IO.userError s!"frugal: {p} does not start like a compacted file"
  let mut v : UInt64 := 0
  for i in [0:8] do
    v := v ||| ((b.get! (0x50 + i)).toUInt64 <<< (8 * i).toUInt64)
  return v

/- The address a link is laid out for comes from a hash of the key it is saved under. On 12-03 the 20th link of a
   ten-million-theorem file drew a range that overlapped one of the imported modules', so it could never be read
   back, and the compile was lost after 3.7 hours. So each link is checked against every file it will be loaded
   beside, and saved again under another key while it overlaps one. (FRUGAL_TEST_ADDR_CLASH=g: test only, treat
   the first key of link g as overlapping.) -/
unsafe def save (file : System.FilePath) (g : Nat) (earlier : Array CompactedRegion) (s : Saved) : IO Unit := do
  let regions := s.cmdState.env.header.regions
  IO.FS.writeFile (file.addExtension "deps") (toJson (groupRegions (regions.map (·.filePath)))).compress
  let others ← (regions ++ earlier).mapM fun r => do
    let b ← headerBase r.filePath
    pure (b, b + r.size.toUInt64, r.filePath)
  let clash := (← IO.getEnv "FRUGAL_TEST_ADDR_CLASH").bind (·.toNat?) == some g
  for k in [0:64] do
    -- the key fixes the address a link is mapped at, so every link gets its own
    let key := if k == 0 then Name.mkNum `_frugal g else Name.mkNum (Name.mkNum `_frugal g) k
    let compactor ← CompactedRegion.save (link file g) key s (regions ++ earlier) none (allowClosures := true)
    Runtime.forget compactor
    let a ← headerBase (link file g)
    let e := a + (← (link file g).metadata).byteSize
    let hit := if clash && k == 0 then some (a, e, link file g) else others.find? fun (b, f, _) => a < f && b < e
    match hit with
    | none =>
      if k > 0 then IO.eprintln s!"frugal: link {g} saved under key {k}, clear of every file it is loaded beside"
      IO.FS.writeFile (file.addExtension "n") (toString g)
      return
    | some (b, f, p) =>
      IO.eprintln s!"frugal: link {g} under key {k} would claim {a}..{e}, overlapping {p} at {b}..{f}; saving it again under another key"
  throw <| IO.userError s!"frugal: no key in 64 gives link {g} an address range clear of the files it is loaded beside"

/- Reading the links back: a link that cannot be read (an overlap left by an older version of this program, a
   damaged file) costs that link and the ones after it, not the compile. The state goes back to the last link that
   reads, the rest are removed, and the work since is done again. Returns the state, the links read, and how many. -/
unsafe def load (file : System.FilePath) (n : Nat) : IO (Saved × Array CompactedRegion × Nat) := do
  let arts : Array ModuleArtifacts ← IO.ofExcept (Json.parse (← IO.FS.readFile (file.addExtension "deps")) >>= fromJson?)
  let deps ← mapRegions arts
  let mut links : Array CompactedRegion := #[]
  let mut last : Option Saved := none
  for g in [1:n+1] do
    match ← (CompactedRegion.read (α := Saved) (link file g) (deps ++ links)).toBaseIO with
    | .ok (s, region) =>
      links := links.push region
      last := some s
    | .error ex =>
      IO.eprintln s!"frugal: link {g} of {n} cannot be read ({ex}); going back to link {g - 1}"
      for h in [g:n+1] do
        try IO.FS.removeFile (link file h) catch _ => pure ()
      IO.FS.writeFile (file.addExtension "n") (toString (g - 1))
      break
  let some s := last | throw <| IO.userError "frugal: no saved state that can be read"
  withImporting do
    Lean.runInitAttrsForModules s.cmdState.env s.initModIdxs {}
  enableInitializersExecution
  IO.eprintln s!"frugal: carried on from link {links.size}, {s.done} commands done before"
  return (s, links, links.size)

/-- Memory this process really holds, in MB: its own (anonymous) pages, not the files it has mapped. The state
links and the imported modules are mapped files; the system can drop and re-read their pages at will, and
counting them made a million-declaration file restart after every few hundred commands. Linux; 0 elsewhere. -/
def residentMB : IO Nat := do
  try
    let s ← IO.FS.readFile "/proc/self/status"
    for line in s.splitOn "\n" do
      if line.startsWith "RssAnon:" then
        match (line.splitOn " ").filter (· != "") with
        | _ :: kb :: _ => return kb.toNat! / 1000
        | _ => return 0
    return 0
  catch _ => return 0

/-- The most memory this process has held so far (VmHWM: resident, mapped files included), in MB. Linux; 0 elsewhere. -/
def peakMB : IO Nat := do
  try
    let s ← IO.FS.readFile "/proc/self/status"
    for line in s.splitOn "\n" do
      if line.startsWith "VmHWM:" then
        match (line.splitOn " ").filter (· != "") with
        | _ :: kb :: _ => return kb.toNat! / 1000
        | _ => return 0
    return 0
  catch _ => return 0

/-- Writes a part (or the module) and notes in `<state>.memory` what that cost: what the process held before
(`RssAnon`), its peak before and after the write, and the file's size, all in MB, after the process's own start
(`base`). The driver adds the line to the process's record, so where a process peaks is measured, not guessed. -/
def measuredWrite (stateFile : System.FilePath) (base : Nat) (path : System.FilePath) (write : IO α) (pieces : Nat := 0) : IO α := do
  let held ← residentMB
  let before ← peakMB
  let r ← write
  let after ← peakMB
  let mb := (← path.metadata).byteSize / 1048576
  IO.FS.writeFile (stateFile.addExtension "memory") s!"{base} {held} {before} {after} {mb} {pieces}"
  return r

/- ## A tactic script, run as a plain loop and cut into segments

   Lean's own runner of a sequence of tactics (`evalSepTactics`) recurses once per step, and each level keeps its
   own copy of "the rest of the script" (for the editor's incremental reuse) until the whole script has ended:
   memory grows with the square of the script's length (2 GB at 8,000 one-line steps; a 100,000-step script does
   not fit in a runner). Here there is no editor and no reuse, so the same steps are run one after another with
   nothing kept. Registered in front of Lean's own elaborators for the three kinds of tactic sequence.

   That leaves time quadratic (a name is looked up by scanning the whole local context) and about 27 KB a step.
   So the OUTERMOST tactic sequence of a `by` block is also cut: after FRUGAL_CUT_STEPS steps, if exactly one goal
   is open, it is a proposition, and neither it nor the hypotheses kept contain unknowns, then
     * the hypotheses the rest of the script can name (and what they and the goal depend on, and instances) are
       kept, the others dropped;
     * `axiom <decl>._cut_<k> : ∀ kept, goal` is added to the working environment and closes the goal;
     * the rest of the script is queued as a `Piece`. The driver elaborates it after the command, against that
       statement, with the same loop (so it is cut again), and keeps the proof as data;
     * when the module is written every `._cut_<k>` is a THEOREM with that proof (`writeModuleWith`).
   A piece that fails (a dropped hypothesis was needed by `assumption`, `simp [*]`, `omega`, ...) cannot prove
   anything else, its statement is fixed; the driver then compiles the whole command again without cuts. -/

/-- steps before a cut; 0 = never cut -/
initialize cutSteps  : IO.Ref Nat ← IO.mkRef 0
/-- a cut needs at least this many steps left -/
initialize cutMinRest : IO.Ref Nat ← IO.mkRef 1
/-- off while a command is compiled again after a failed piece -/
initialize cutOn     : IO.Ref Bool ← IO.mkRef true
/-- nesting of tactic sequences being run; only the outermost one (0) is cut -/
initialize cutDepth  : IO.Ref Nat ← IO.mkRef 0
/-- the pieces cut off while the current command (or piece) was elaborated -/
initialize cutQueue  : IO.Ref (Array Piece) ← IO.mkRef #[]
/-- number of the next cut in this module -/
initialize cutNext   : IO.Ref Nat ← IO.mkRef 0
initialize cutLog    : IO.Ref Bool ← IO.mkRef false
/-- the declaration being elaborated is a `theorem` (set by `noteDeclaration`; true while a piece runs) -/
initialize cutInTheorem : IO.Ref Bool ← IO.mkRef false
/-- FRUGAL_CUT_DEFS=1: also cut proofs inside definitions and instances -/
initialize cutDefs   : IO.Ref Bool ← IO.mkRef false

/-- Every identifier in `stx`, and every dotted prefix of it, is last mentioned at step `j`. -/
partial def noteIdents (j : Nat) (stx : Syntax) (m : Std.HashMap Name Nat) : Std.HashMap Name Nat :=
  match stx with
  | .ident _ _ val _ => prefixes val.eraseMacroScopes m
  | .node _ k args =>
    if k == `Frugal.lazy then
      -- a bracket the parser skipped (see "parsed only when the elaborator reaches it"): its identifiers are
      -- read off the text, generously (every word, every dotted prefix)
      match args.getD 0 Syntax.missing with
      | Syntax.atom (SourceInfo.original lead p _ q) _ => words lead.str p.byteIdx q.byteIdx m
      | _ => m
    else args.foldl (fun m a => noteIdents j a m) m
  | _ => m
where
  words (src : String) (p q : Nat) (m : Std.HashMap Name Nat) : Std.HashMap Name Nat := Id.run do
    let mut m := m
    -- read in place (a lazy bracket can be hundreds of megabytes; see `textKeys`). A run that starts with a
    -- digit is a number or a numeric projection, never a name component: skipped (bigproof: 1e7 numbers)
    let q := min q src.utf8ByteSize
    let mut n := Name.anonymous      -- the dotted name read so far
    let mut i : String.Pos.Raw := ⟨p⟩
    while i.byteIdx < q do
      let c := String.Pos.Raw.get src i
      if isIdRest c then
        let s := i
        while i.byteIdx < q && isIdRest (String.Pos.Raw.get src i) do i := String.Pos.Raw.next src i
        if c.isDigit then
          n := Name.anonymous
        else
          n := .str n (Substring.Raw.mk src s i).toString; m := m.insert n j
      else
        unless c == '.' do n := Name.anonymous
        i := String.Pos.Raw.next src i
    return m
  prefixes (n : Name) (m : Std.HashMap Name Nat) : Std.HashMap Name Nat :=
    match n with
    | .str p _ => prefixes p (m.insert n j)
    | .num p _ => prefixes p m
    | .anonymous => m

def indexIdents (steps : Array Syntax) : Std.HashMap Name Nat := Id.run do
  let mut m : Std.HashMap Name Nat := {}
  let mut j := 0
  while j < steps.size do
    m := noteIdents j steps[j]! m
    j := j + 2
  return m

def isCutName : Name → Bool
  | .str _ s => s.startsWith "_cut_"
  | _ => false

open Lean.Elab.Tactic Lean.Meta in
/-- Tries to cut the script before step `i`. True if the goal was closed by a placeholder and the rest queued. -/
def tryCut (declName : Name) (steps : Array Syntax) (i : Nat) (lastUse : Std.HashMap Name Nat) : TacticM Bool := do
  let opts ← getOptions
  if Elab.async.get opts then return false          -- the queue and the depth are not per thread
  if (← getEnv).header.isModule then return false   -- visibility of the placeholder in a `module`: not worked out
  -- A proof inside a definition is abstracted by Lean into `<def>._proof_<n>`; cut, that constant and the
  -- definition's value would differ from stock (in a proof only, but they would differ). So: theorems only.
  unless (← cutInTheorem.get) || (← cutDefs.get) do return false
  let [g] ← getUnsolvedGoals | return false
  g.withContext do
    let T ← instantiateMVars (← g.getType)
    if T.hasMVar then return false
    unless (← isProp T) do return false              -- data is never cut: a definition must keep its value
    -- which hypotheses to keep: walk the context from the newest one back
    let decls := (← getLCtx).foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d
    let mut used : CollectFVars.State := collectFVars {} T
    for inst in (← getLocalInstances) do
      used := used.add inst.fvar.fvarId!
    let mut seen : NameSet := {}
    let mut kept : Array Expr := #[]
    for d in decls.reverse do
      let nm := d.userName
      let mut k := used.fvarSet.contains d.fvarId || d.binderInfo.isInstImplicit
      if !k then
        if nm.hasMacroScopes then
          k := true                                    -- unnameable: `rename_i`, `next`, `case` reach these by position
        else if !seen.contains nm then                 -- only the newest hypothesis of a name can be named
          k := nm == `this || (lastUse.get? nm).any (· ≥ i)
      seen := seen.insert nm
      if k then
        let ty ← instantiateMVars d.type
        if ty.hasMVar then return false
        used := collectFVars used ty
        -- a `have` keeps its value in the context but nothing may look at it: only a real `let` is followed
        if let some v := d.value? then
          let v ← instantiateMVars v
          if v.hasMVar then return false
          used := collectFVars used v
        kept := kept.push d.toExpr
    let fvars := kept.reverse
    let stmt ← instantiateMVars (← mkForallFVars fvars T (usedLetOnly := false))
    if stmt.hasMVar || stmt.hasFVar then return false -- e.g. the goal depends on the recursion handle
    let us := (collectLevelParams {} stmt).params.toList
    let k ← cutNext.modifyGet fun k => (k, k + 1)
    let axName := Name.str declName s!"_cut_{k}"
    if (← getEnv).contains axName then return false
    addDecl <| .axiomDecl { name := axName, levelParams := us, type := stmt, isUnsafe := false }
    -- the placeholder applied to the kept hypotheses (a `let` in the statement takes no argument)
    let mut t := stmt
    let mut args := #[]
    for x in fvars do
      match t with
      | .forallE _ _ b _ => args := args.push x; t := b
      | .letE _ _ _ b _ => t := b
      | _ => throwError "frugal: internal error, the statement of {axName} has too few binders"
    g.assign (mkAppN (mkConst axName (us.map mkLevelParam)) args)
    cutQueue.modify (·.push {
      axName, declName, arity := fvars.size, steps, start := i, lastUse, opts,
      ns := (← getCurrNamespace), openDecls := (← getOpenDecls), levelNames := (← Term.getLevelNames) })
    if (← cutLog.get) then
      IO.eprintln s!"frugal: cut {axName} before step {i / 2 + 1} of {(steps.size + 1) / 2}; kept {fvars.size} of {decls.size} hypotheses"
    return true

open Lean.Elab.Tactic in
/-- Runs `steps[start:]` (tactics at even positions, separators at odd ones), cutting when the budget is used. -/
def runScript (declName? : Option Name) (steps : Array Syntax) (start : Nat) (lastUse? : Option (Std.HashMap Name Nat)) :
    TacticM Unit := do
  let on ← cutOn.get
  let allSteps ← cutSteps.get
  let budget := if on && declName?.isSome then allSteps else 0
  let minRest ← cutMinRest.get
  let mut lastUse? := lastUse?
  let mut nextTry := start + 2 * budget
  let mut i := start
  while i < steps.size do
    if budget > 0 && i ≥ nextTry then
      if (steps.size - i + 1) / 2 ≥ minRest then
        let lastUse ← match lastUse? with
          | some m => pure m
          | none => let m := indexIdents steps; lastUse? := some m; pure m
        if (← tryCut declName?.get! steps i lastUse) then
          return
      -- not here (several goals, unknowns, data): try again a little later
      nextTry := i + 2 * max 1 (budget / 10)
    evalTactic steps[i]!
    i := i + 2

open Lean.Elab.Tactic in
def seqLoop (stx : Syntax) : TacticM Unit := do
  let depth ← cutDepth.get
  cutDepth.set (depth + 1)
  try
    if depth == 0 && (← cutSteps.get) > 0 then
      runScript (← Term.getDeclName?) stx.getArgs 0 none
    else
      let steps := stx.getArgs   -- tactics at even positions, separators at odd ones
      let mut i := 0
      while i < steps.size do
        evalTactic steps[i]!
        i := i + 2
  finally
    cutDepth.set depth

open Lean.Elab.Tactic in
unsafe def installPlainSequences : IO Unit := do
  KeyedDeclsAttribute.addBuiltin tacticElabAttribute ``Lean.Parser.Tactic.tacticSeq1Indented `Frugal.seq1Indented
    (fun stx => seqLoop stx[0])
  KeyedDeclsAttribute.addBuiltin tacticElabAttribute ``Lean.Parser.Tactic.seq1 `Frugal.seq1
    (fun stx => seqLoop stx[0])
  KeyedDeclsAttribute.addBuiltin tacticElabAttribute ``Lean.Parser.Tactic.tacticSeqBracketed `Frugal.seqBracketed
    (fun stx => do
      let initInfo ← mkInitialTacticInfo stx[0]
      withRef stx[2] <| closeUsingOrAdmit do
        withInfoContext (pure ()) initInfo
        seqLoop stx[1])

/- ## A large bracketed term, parsed only when the elaborator reaches it

   Lean parses a whole command before it elaborates any of it, and the parser needs about 13 KB of memory per
   leaf of a large term (360 times the source text): for the conjunct tree that is more than the elaborator
   needs. So with FRUGAL_LAZY_BYTES=n the text of every `( … )` and `⟨ … ⟩` of at least n bytes is skipped by
   the parser: the syntax tree gets a small placeholder that only knows where the text is. When the elaborator
   reaches the placeholder, that text is parsed (its own large brackets are placeholders again) and elaborated,
   normally in a scope of its own (above), and its syntax is dropped. So neither the syntax tree nor the
   elaboration state of the whole term ever exists.

   How: `scanBrackets` matches the brackets of the file once, at text level (comments, strings, characters
   skipped). `lazyCategoryParserFn` is put where Lean keeps "the parser of a syntax category" (a global the
   environment reads when it is made): for the category `term`, at the start of such a bracket, outside
   quotations, it pushes the placeholder, jumps to the closing bracket, and lets the trailing parsers
   (application, projection, infix operators) go on. `elabLazy` parses the text with Lean's own parser, limited
   to that stretch of the input, and elaborates the result with the expected type it was given.

   What sees syntax before it is elaborated sees a placeholder instead of the bracket. Known places and what is
   done: implicit lambdas (the placeholder is a `no_implicit_lambda%` node, so the decision is taken on the
   real syntax); the analysis of operator trees (`binop%` and relatives look through parentheses: `openOps`
   parses the placeholders in exactly the positions that analysis visits, before it runs); quotations (never
   lazy). Anything else that needs the real syntax (a pattern, a binder, a nested `(← …)`) fails, and a
   command that reports any error is run again with all of this off (`stepCommand`), so errors are stock's. -/

/-- smallest bracket (bytes) that is parsed lazily; 0 = never -/
initialize lazyBytes   : IO.Ref Nat ← IO.mkRef 0
/-- start of a large bracket ↦ the position after its closing bracket (byte offsets in the file) -/
initialize lazyRegions : IO.Ref (Std.HashMap Nat Nat) ← IO.mkRef {}
/-- off while a command is run again after an error -/
initialize lazyOn      : IO.Ref Bool ← IO.mkRef false
/-- placeholders parsed so far -/
initialize lazyCount   : IO.Ref Nat ← IO.mkRef 0

/- ## The text is mapped, never copied (frugal_text.cpp)

A file's text is a `String` whose bytes are the file's own pages, read in by the system as they are touched: one
command of any length costs memory only for the stretch being worked on. Nothing below copies the whole text: scans
read it in place, and the hash Lean takes of a command's text is taken in place too. -/

@[extern "frugal_map_text"] opaque mapTextC (path : @& String) : IO String
@[extern "frugal_range_hash"] opaque rangeHashC (s : @& String) (b e : USize) : UInt64

/-- whether `rangeHashC` agrees with Lean's own hash here (checked at start; if not, the text is copied to hash it) -/
initialize rangeHashOk : IO.Ref Bool ← IO.mkRef false

def checkRangeHash : IO Unit := do
  let samples := #["", "a", "theorem t : 1 = 1 := rfl", "⟨a, b⟩ ∧ «x y» -- ∃", String.ofList (List.replicate 1000 'z')]
  let ok := samples.all fun s => rangeHashC ("  " ++ s ++ "\n") 2 (2 + s.utf8ByteSize).toUSize == hash s
  rangeHashOk.set ok
  unless ok do IO.eprintln "frugal: the in-place hash differs from Lean's here; command texts are copied to hash them"

/-- Lean's hash of the text from byte `b` to byte `e` of `s` -/
def rangeHash (s : String) (b e : Nat) : UInt64 :=
  if unsafe (unsafeBaseIO rangeHashOk.get) then rangeHashC s b.toUSize e.toUSize
  else hash (Substring.Raw.mk s ⟨b⟩ ⟨e⟩).toString

/-- a file's text: mapped (FRUGAL_MAP_TEXT=0: read into memory, as before) -/
def readText (f : System.FilePath) : IO String := do
  if (← IO.getEnv "FRUGAL_MAP_TEXT") == some "0" then return ← IO.FS.readFile f
  try mapTextC f.toString catch e =>
    IO.eprintln s!"frugal: {f} not mapped ({e}); read instead"
    IO.FS.readFile f

@[inline] def byteAt (s : String) (i : Nat) : UInt8 := if h : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos then s.getUTF8Byte ⟨i⟩ h else 0

@[extern "frugal_patch_file"] opaque patchFileC (path : @& String) (off : USize) (s : @& String) : IO Unit

/-- Overwrites bytes [a, b) of `file` (whose text is `src`) with `name` then spaces, keeping every line break, a
megabyte at a time (a piece may be most of a giant command). -/
def overwriteRange (file : System.FilePath) (src : String) (a b : Nat) (name : String) : IO Unit := do
  patchFileC file.toString a.toUSize name
  let mut i := a + name.utf8ByteSize
  while i < b do
    let e := min b (i + 1048576)
    let mut chunk := ""
    for j in [i:e] do
      let c := byteAt src j
      chunk := chunk.push (if c == 10 then '\n' else if c == 13 then '\r' else ' ')
    patchFileC file.toString i.toUSize chunk
    i := e

/-- Matches `( )` and `⟨ ⟩` over the whole text; returns the pairs of at least `min` bytes. Comments, string and
character literals and `«…»` names are skipped. A closing bracket of the wrong kind empties the stack: nothing
around it becomes a region. -/
def scanBrackets (input : String) (min : Nat) : Std.HashMap Nat Nat := Id.run do
  let n := input.utf8ByteSize
  let mut regions : Std.HashMap Nat Nat := {}
  let mut stack : Array (Nat × Bool) := #[]   -- (start, is ⟨)
  let mut i := 0
  let mut prevIdent := false                  -- the previous byte could end an identifier (then `'` is a prime)
  while i < n do
    let c := byteAt input (i)
    let mut wasIdent := false
    if c == 45 && i + 1 < n && byteAt input (i+1) == 45 then               -- "--": to the end of the line
      while i < n && byteAt input (i) != 10 do i := i + 1
    else if c == 47 && i + 1 < n && byteAt input (i+1) == 45 then          -- "/-" … "-/", nested
      let mut depth := 1
      i := i + 2
      while i < n && depth > 0 do
        if byteAt input (i) == 47 && i + 1 < n && byteAt input (i+1) == 45 then depth := depth + 1; i := i + 2
        else if byteAt input (i) == 45 && i + 1 < n && byteAt input (i+1) == 47 then depth := depth - 1; i := i + 2
        else i := i + 1
    else if c == 34 then                                         -- a string: to the closing quote
      i := i + 1
      while i < n && byteAt input (i) != 34 do
        i := if byteAt input (i) == 92 then i + 2 else i + 1
      i := i + 1
    else if c == 39 && !prevIdent then                           -- a character literal: 'x', '\n', '\'' …
      if i + 2 < n && byteAt input (i+1) == 92 then
        i := i + 3
        while i < n && byteAt input (i) != 39 && byteAt input (i) != 10 do i := i + 1
        i := i + 1
      else
        -- one character (1 to 4 bytes), then the closing quote; anything else: not a literal, go on
        let len := if i + 1 < n then (if byteAt input (i+1) < 128 then 1 else if byteAt input (i+1) < 224 then 2 else if byteAt input (i+1) < 240 then 3 else 4) else 1
        if i + 1 + len < n && byteAt input (i+1+len) == 39 then i := i + len + 2 else i := i + 1
    else if c == 194 && i + 1 < n && byteAt input (i+1) == 171 then         -- «name»
      i := i + 2
      while i + 1 < n && !(byteAt input (i) == 194 && byteAt input (i+1) == 187) do i := i + 1
      i := i + 2
    else if c == 40 then
      stack := stack.push (i, false); i := i + 1
    else if c == 226 && i + 2 < n && byteAt input (i+1) == 159 && byteAt input (i+2) == 168 then    -- ⟨
      stack := stack.push (i, true); i := i + 3
    else if c == 41 || (c == 226 && i + 2 < n && byteAt input (i+1) == 159 && byteAt input (i+2) == 169) then  -- ) or ⟩
      let angle := c != 41
      let stop := if angle then i + 3 else i + 1
      match stack.back? with
      | some (start, a) =>
        if a == angle then
          stack := stack.pop
          if stop - start ≥ min then regions := regions.insert start stop
        else
          stack := #[]
      | none => pure ()
      i := stop
    else
      wasIdent := (c ≥ 48 && c ≤ 57) || (c ≥ 65 && c ≤ 90) || (c ≥ 97 && c ≤ 122) || c == 95 || c == 39 || c ≥ 128
      i := i + 1
    prevIdent := wasIdent
  return regions

@[noinline] unsafe def lazyStopAt (pos : Nat) : Option Nat := unsafeBaseIO do
  if !(← lazyOn.get) then return none
  return (← lazyRegions.get)[pos]?

def isLazyNode (stx : Syntax) : Bool :=
  stx.isOfKind ``Lean.Parser.Term.noImplicitLambda && stx[1].isOfKind `Frugal.lazy

open Lean.Parser in
unsafe def lazyCategoryParserFn (orig : CategoryParserFn) : CategoryParserFn := fun catName ctx s =>
  if catName != `term || ctx.quotDepth != 0 then orig catName ctx s else
  match lazyStopAt s.pos.byteIdx with
  | none => orig catName ctx s
  | some stop =>
    if stop > ctx.endPos.byteIdx then orig catName ctx s else
    let p := s.pos
    let q : String.Pos.Raw := ⟨stop⟩
    let s1 := whitespace ctx (s.setPos q)
    if s1.hasError then orig catName ctx s else
    let input := ctx.inputString
    let info := SourceInfo.original ⟨input, p, p⟩ p ⟨input, q, s1.pos⟩ q
    let node := Syntax.node .none ``Lean.Parser.Term.noImplicitLambda
      #[Syntax.atom (.synthetic p p) "no_implicit_lambda%", Syntax.node .none `Frugal.lazy #[Syntax.atom info "frugal_lazy%"]]
    let s2 := { s1 with stxStack := s1.stxStack.push node, lhsPrec := maxPrec }
    -- the trailing parsers go on from here, as after any leading term
    match getCategory (parserExtension.getState ctx.env).categories `term with
    | some cat => trailingLoop cat.tables ctx s2
    | none => s2

/-- The real syntax of a placeholder: Lean's term parser on that stretch of the file and nothing after it. -/
def parseLazy (stx : Syntax) : CoreM Syntax := do
  let .atom (.original _ p _ q) _ := stx[1][0] | throwError "frugal: not a lazy term"
  let fm ← getFileMap
  let input := fm.source
  if h : q ≤ input.rawEndPos then
    let ictx := Parser.InputContext.mk input (← getFileName) q h fm
    let env ← getEnv
    let pmctx : Parser.ParserModuleContext :=
      { env, options := ← getOptions, currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
    let s := (Parser.categoryParserFnImpl `term).run ictx pmctx (Parser.getTokenTable env)
      { Parser.mkParserState input with pos := p }
    if s.hasError || !s.allErrors.isEmpty then
      throwError "frugal: the text of a lazy term does not parse: {s.toErrorMsg ictx}"
    unless s.pos == q && s.stxStack.size == 1 do
      throwError "frugal: the text of a lazy term is not one term"
    lazyCount.modify (· + 1)
    return s.stxStack.back
  else
    throwError "frugal: a lazy term outside the file"

open Lean.Elab.Term in
def elabLazy : TermElab := fun stx expectedType? => do
  -- reached through `no_implicit_lambda%`: the decision about implicit lambdas is taken now, on the real syntax
  let stx' ← parseLazy (mkNullNode #[mkNullNode, stx])
  let T? := expectedType?.map fun t => if hasNoImplicitLambdaAnnotation t then t.mdataExpr! else t
  withRef stx' <| elabTerm stx' T?

open Lean.Elab.Term in
/-- The analysis of an operator tree (`binop%`, `unop%`, `leftact%`, `rightact%`; `binrel%` runs it on both
sides) looks through parentheses and macros. This walks the same positions and parses the placeholders it
meets, so that the analysis sees what it would have seen. Returns the same object if nothing changed. -/
partial def openOps (s : Syntax) : TermElabM Syntax := do
  if isLazyNode s then
    return ← openOps (← parseLazy s)
  let k := s.getKind
  let inArg (s : Syntax) (i : Nat) : TermElabM Syntax := do
    let a ← openOps s[i]
    return if ptrEq a s[i] then s else s.setArg i a
  if k == ``Lean.Parser.Term.binop || k == ``Lean.Parser.Term.binop_lazy then
    inArg (← inArg s 2) 3
  else if k == ``Lean.Parser.Term.leftact then inArg s 3
  else if k == ``Lean.Parser.Term.rightact then inArg s 2
  else if k == ``Lean.Parser.Term.unop then inArg s 2
  else if k == ``Lean.Parser.Term.paren then
    if hasCDot s[1] (TSyntax.mk s[0][1] : HygieneInfo).getHygieneInfo then return s else inArg s 1
  else
    match (← liftMacroM <| expandMacroImpl? (← getEnv) s) with
    | some (_, s?) =>
      let s' ← liftMacroM <| liftExcept s?
      let s'' ← openOps s'
      return if ptrEq s' s'' then s else s''
    | none => return s
where
  ptrEq (a b : Syntax) : Bool := unsafe ptrAddrUnsafe a == ptrAddrUnsafe b

/- ## A large term, elaborated in a scope of its own

   While one declaration is elaborated Lean keeps, until the declaration ends, everything every sub-term needed:
   the unknowns it created, their assignments, the caches. For a term with a million leaves that is tens of
   gigabytes although the finished term is small. Here a large sub-term whose expected type is known and has no
   unknowns (and whose local context has none) is elaborated in a nested scope: its own level of the
   metavariable context (outer unknowns cannot be assigned from inside), finished completely there (pending
   problems solved, default instances applied, tactic blocks run), and only the closed result leaves the scope;
   the metavariable context and the caches are put back to what they were. Recursion gives the tree.

   The result: a proof inside the body of a theorem becomes an auxiliary theorem `<decl>._term_<n>` over the
   local variables it uses, and the constant applied to them is returned; anything else (a piece of a
   statement, data, a proof inside a definition) is returned as it is, so statements and definitions are the
   terms stock Lean builds. If the scope cannot finish (an error, unknowns left, a `let rec`), everything it did
   is undone and Lean's own elaborator runs on the same syntax as if this code were not there.

   Registered in front of every built-in term elaborator; it looks at the size of the term's source text
   (FRUGAL_TERM_BYTES; 0 = never, the default) and at nothing else of the syntax. -/

/-- smallest source text (bytes) of a term that gets a scope of its own; 0 = never -/
initialize termBytes  : IO.Ref Nat ← IO.mkRef 0
/-- the syntax nodes (addresses) being elaborated in a scope right now: Lean's own elaborator is running on them -/
initialize termActive : IO.Ref (Array USize) ← IO.mkRef #[]
/-- where the body of the theorem being elaborated is in the source (set by `noteDeclaration`) -/
initialize termBody   : IO.Ref (Option (Nat × Nat)) ← IO.mkRef none
/-- scopes finished, of which auxiliary theorems, scopes abandoned -/
initialize termStats  : IO.Ref (Nat × Nat × Nat) ← IO.mkRef (0, 0, 0)
initialize termLog    : IO.Ref Bool ← IO.mkRef false
/-- smallest source text (bytes) of a proposition in a theorem's statement that becomes a definition; 0 = never -/
initialize stmtBytes  : IO.Ref Nat ← IO.mkRef 0
/-- where the statement (signature) of the theorem being elaborated is in the source (set by `noteDeclaration`) -/
initialize termSig    : IO.Ref (Option (Nat × Nat)) ← IO.mkRef none
/-- store each statement piece with equal sub-terms once (FRUGAL_STMT_SHARE=0: as elaborated) -/
initialize stmtShare  : IO.Ref Bool ← IO.mkRef true
/-- statement pieces made -/
initialize stmtMade   : IO.Ref Nat ← IO.mkRef 0
/-- FRUGAL_SPLIT=1 under rolling parts and no window -/
initialize splitOn    : IO.Ref Bool ← IO.mkRef false
/-- the command being run may be split (rolling may end a part here, and it was not refused a split) -/
initialize splitArmed : IO.Ref Bool ← IO.mkRef false
/-- FRUGAL_SPLIT_PIECES: split after this many pieces of this process (tests); 0 = by memory -/
initialize splitEvery : IO.Ref Nat ← IO.mkRef 0
/-- FRUGAL_MAX_MB, for the split -/
initialize splitMB    : IO.Ref Nat ← IO.mkRef 0
/-- pieces this process has made -/
initialize splitSeen  : IO.Ref Nat ← IO.mkRef 0
/-- FRUGAL_WRITE_FACTOR (5): writing a part out (Lean's compacted-file writer) holds, on top of what the process
already holds, about this many times the memory the part's new declarations take (12-05, `bigproof 1e7`: parts of
2.3 GB, cut when the process held 2.5 GB, then peaks of 10.3-12.5 GB while each was written) -/
initialize writeFactor : IO.Ref Nat ← IO.mkRef 5
/-- what this process held before it made anything (its imports are mapped files, not counted) -/
initialize baseMB     : IO.Ref Nat ← IO.mkRef 0

/-- Whether a command split now keeps this process inside `maxMB` to the end: what it holds, plus what writing out
the part it made will take (`writeFactor` times what it made). Cutting only when the line itself is passed lets
the write that follows go far past it; this keeps the whole process, write included, under the line, whatever the
size of the theorem. -/
def splitNowMB (maxMB : Nat) : IO Bool := do
  let r ← residentMB
  return r + (← writeFactor.get) * (r - (← baseMB.get)) > maxMB
/-- the pieces of the command being run, in the order made: name, statement piece or not, and the byte range of
its syntax if the piece took no local variables and the syntax is the parser's own -/
initialize splitMade  : IO.Ref (Array (Name × Bool × Option (Nat × Nat))) ← IO.mkRef #[]
/-- the environment at the moment the command was stopped (the pieces' declarations are read from it) -/
initialize splitEnv   : IO.Ref (Option Environment) ← IO.mkRef none
/-- set by a split: the ranges of this process's text to overwrite, and the name each becomes -/
initialize splitRanges : IO.Ref (Array (Nat × Nat × Name)) ← IO.mkRef #[]
/-- number of the next auxiliary theorem of this process (a paused run continues from the saved cut counter) -/
initialize termNext   : IO.Ref Nat ← IO.mkRef 0
/-- on while a command that reported an error is run again as stock would run it -/
initialize termOff    : IO.Ref Bool ← IO.mkRef false
/-- commands run again that way -/
initialize termRedone : IO.Ref Nat ← IO.mkRef 0

open Lean.Elab.Term Lean.Meta in
/-- `theorem <decl>._term_<n> : ∀ (the local variables `e` and `T` use), T := fun … => e`, applied to those
variables. None if `e` mentions something that cannot be passed as an argument (the recursion handle). -/
def mkTermTheorem (T e : Expr) : TermElabM (Option Expr) := do
  let lctx ← getLCtx
  let mut used := collectFVars (collectFVars {} T) e
  let mut kept : Array Expr := #[]
  for d in (lctx.foldl (init := #[]) fun acc d => acc.push d).reverse do
    if used.fvarSet.contains d.fvarId then
      if d.isImplementationDetail then return none
      used := collectFVars used (← instantiateMVars d.type)
      if let some v := d.value? then used := collectFVars used (← instantiateMVars v)
      kept := kept.push d.toExpr
  let fvars := kept.reverse
  let type ← instantiateMVars (← mkForallFVars fvars T (usedLetOnly := false))
  let value ← instantiateMVars (← mkLambdaFVars fvars e (usedLetOnly := false))
  if type.hasMVar || type.hasFVar || value.hasMVar || value.hasFVar then return none
  let us := (collectLevelParams (collectLevelParams {} type) value).params.toList
  -- named with a counter of our own: Lean's generator of auxiliary names is shared with `match_<n>` and
  -- `_proof_<n>`, whose numbers must stay what stock gives them
  let some declName ← getDeclName? | return none
  let env ← getEnv
  let mut k ← termNext.get
  while env.contains (Name.str declName s!"_term_{k}") do k := k + 1   -- e.g. after a restart of the process
  termNext.set (k + 1)
  let name := Name.str declName s!"_term_{k}"
  addDecl <| .thmDecl { name, levelParams := us, type, value }
  let mut t := type
  let mut args := #[]
  for x in fvars do
    match t with
    | .forallE _ _ b _ => args := args.push x; t := b
    | .letE _ _ _ b _ => t := b
    | _ => return none
  return some (mkAppN (mkConst name (us.map mkLevelParam)) args)

/- ## A statement in pieces

   A theorem's statement is elaborated whole in one command, and Lean's passes after it (the kernel, the axiom
   bookkeeping when the file is written) walk it again under every auxiliary theorem whose statement is a part of
   it. With FRUGAL_STMT_BYTES a large proposition inside the statement, once its scope has finished it, becomes

       @[reducible] def <decl>._stmt_<k> : ∀ (the local variables it uses), Prop := fun … => p

   and the statement names it. The theorem's statement is then a graph of definitions whose root it is (DESIGN
   section 4, F3: "a statement too big to write as one term becomes a graph of definitions, and its meaning is
   the graph's root"). Each definition is an ordinary declaration the unmodified checker checks, and the join
   requires every name a statement mentions to be in its table, checked, so the meaning is fixed and visible.
   This is not stock Lean's term for the statement: it is only for statements too big for one process, and it is
   off by default. A proof elaborated against a piece unfolds it where it must (it is reducible). -/

open Lean.Elab.Term Lean.Meta in
/-- `def <decl>._stmt_<n> : ∀ (locals p uses), Prop := fun … => p`, reducible, applied to those locals. -/
def mkStmtDef (p : Expr) : TermElabM (Option Expr) := do
  let lctx ← getLCtx
  let mut used := collectFVars {} p
  let mut kept : Array Expr := #[]
  for d in (lctx.foldl (init := #[]) fun acc d => acc.push d).reverse do
    if used.fvarSet.contains d.fvarId then
      if d.isImplementationDetail then return none
      used := collectFVars used (← instantiateMVars d.type)
      if let some v := d.value? then used := collectFVars used (← instantiateMVars v)
      kept := kept.push d.toExpr
  let fvars := kept.reverse
  let type ← instantiateMVars (← mkForallFVars fvars (mkSort Level.zero) (usedLetOnly := false))
  let value ← instantiateMVars (← mkLambdaFVars fvars p (usedLetOnly := false))
  if type.hasMVar || type.hasFVar || value.hasMVar || value.hasFVar then return none
  -- the piece is kept only here (the statement holds its name), so store it with equal sub-terms once
  let value := if (← stmtShare.get) then ShareCommon.shareCommon value else value
  let us := (collectLevelParams (collectLevelParams {} type) value).params.toList
  let some declName ← getDeclName? | return none
  let env ← getEnv
  let mut k ← termNext.get
  while env.contains (Name.str declName s!"_stmt_{k}") do k := k + 1
  termNext.set (k + 1)
  let name := Name.str declName s!"_stmt_{k}"
  addDecl <| .defnDecl { name, levelParams := us, type, value, hints := .abbrev, safety := .safe }
  setReducibilityStatus name .reducible
  stmtMade.modify (· + 1)
  let mut t := type
  let mut args := #[]
  for x in fvars do
    match t with
    | .forallE _ _ b _ => args := args.push x; t := b
    | .letE _ _ _ b _ => t := b
    | _ => return none
  return some (mkAppN (mkConst name (us.map mkLevelParam)) args)

/-- Whether bytes [a, b) of `src` are a whole term by the text alone, for a split to overwrite: a large bracket
(`( … )` or `⟨ … ⟩`, from the lazy brackets' map), or everything inside a large `( … )` but its blanks. -/
def bracketed (src : String) (a b : Nat) : IO Bool := do
  let rs ← lazyRegions.get
  if rs.get? a == some b then return true
  let blank (c : UInt8) : Bool := c == 32 || c == 10 || c == 13 || c == 9
  let mut o := a
  while o > 0 && blank (byteAt src (o - 1)) do o := o - 1
  if o == 0 || byteAt src (o - 1) != 40 then return false   -- '('
  let some c := rs.get? (o - 1) | return false
  if c == 0 || byteAt src (c - 1) != 41 then return false   -- ')'
  let mut e := b
  while e < c - 1 && blank (byteAt src e) do e := e + 1
  return e == c - 1

open Lean.Elab.Term Lean.Meta in
unsafe def termScope : TermElab := fun stx expectedType? => do
  if (← termOff.get) then throwUnsupportedSyntax
  -- our own calls of `elabTerm` on the same term must not count as nesting: Lean's limit stays where it is
  let sameDepth (x : TermElabM Expr) : TermElabM Expr :=
    withTheReader Core.Context (fun c => { c with currRecDepth := c.currRecDepth - 1 }) x
  if isLazyNode stx then
    -- a bracket that was skipped by the parser: parse it now, elaborate the real syntax in its place
    let stx' ← parseLazy stx
    return ← withRef stx' <| sameDepth <| elabTerm stx' expectedType?
  let some p := stx.getPos? | throwUnsupportedSyntax
  let some q := stx.getTailPos? | throwUnsupportedSyntax
  let addr := ptrAddrUnsafe stx
  if (← termActive.get).contains addr then throwUnsupportedSyntax   -- we are inside: now Lean's own elaborator
  if stx.isOfKind ``Lean.Parser.Term.hole || stx.isOfKind ``Lean.Parser.Term.syntheticHole then throwUnsupportedSyntax
  -- an operator tree with lazily parsed brackets in it: parse those its analysis would look into, start again
  let lazyMin ← lazyBytes.get
  if lazyMin > 0 && q.byteIdx - p.byteIdx ≥ lazyMin then
    let k := stx.getKind
    if k == ``Lean.Parser.Term.binop || k == ``Lean.Parser.Term.binop_lazy || k == ``Lean.Parser.Term.unop
        || k == ``Lean.Parser.Term.leftact || k == ``Lean.Parser.Term.rightact then
      let stx' ← openOps stx
      if ptrAddrUnsafe stx' != addr then
        return ← sameDepth <| elabTerm stx' expectedType?
    else if k == ``Lean.Parser.Term.binrel || k == ``Lean.Parser.Term.binrel_no_prop then
      let l ← openOps stx[2]
      let r ← openOps stx[3]
      if ptrAddrUnsafe l != ptrAddrUnsafe stx[2] || ptrAddrUnsafe r != ptrAddrUnsafe stx[3] then
        return ← sameDepth <| elabTerm ((stx.setArg 2 l).setArg 3 r) expectedType?
  let min ← termBytes.get
  if min == 0 then throwUnsupportedSyntax
  let some T := expectedType? | throwUnsupportedSyntax
  if q.byteIdx - p.byteIdx < min then throwUnsupportedSyntax
  if (← read).inPattern then throwUnsupportedSyntax
  let T ← instantiateMVars T
  if T.hasMVar then throwUnsupportedSyntax
  for d in (← getLCtx) do
    if d.type.hasMVar then
      if (← instantiateMVars d.type).hasMVar then throwUnsupportedSyntax
    if let some v := d.value? (allowNondep := true) then
      if v.hasMVar then
        if (← instantiateMVars v).hasMVar then throwUnsupportedSyntax
  let savedCache := (← getThe Meta.State).cache
  let savedTerm ← getThe Term.State
  let pieces := (← cutQueue.get).size
  termActive.modify (·.push addr)
  let r ← try
      let r ← withNewMCtxDepth do
        let e ← Term.withSynthesize (postpone := .no) <| sameDepth <| Term.elabTerm stx (some T)
        let e ← instantiateMVars e
        if e.hasMVar then throwError "frugal: unknowns left in the scope"
        if (← getThe Term.State).letRecsToLift.length != savedTerm.letRecsToLift.length then
          throwError "frugal: a `let rec` in the scope"
        -- a proof in the body of a theorem: its own theorem
        let inBody := match (← termBody.get) with
          | some (a, b) => a ≤ p.byteIdx && q.byteIdx ≤ b
          | none => false
        if inBody && !e.hasSorry then
          if (← isProp T) then
            if (← isDefEq (← inferType e) T) then
              if let some app ← mkTermTheorem T e then
                return (app, true)
        -- a proposition in a theorem's statement: a definition of its own (FRUGAL_STMT_BYTES)
        let sMin ← stmtBytes.get
        let inSig := match (← termSig.get) with
          | some (a, b) => a ≤ p.byteIdx && q.byteIdx ≤ b
          | none => false
        if inSig && sMin > 0 && q.byteIdx - p.byteIdx ≥ sMin && T.isProp && !e.hasSorry then
          if let some app ← mkStmtDef e then
            return (app, false)
        return (e, false)
      pure (some r)
    catch ex =>
      if (← termLog.get) then
        IO.eprintln s!"frugal: scope at {p.byteIdx}..{q.byteIdx} ({stx.getKind}) abandoned: {(← ex.toMessageData.toString).take 120}"
      pure none
    finally termActive.modify (·.pop)
  match r with
  | none =>
    -- undone by the caller (`elabUsingElabFnsAux` restores the state it saved), then Lean's own elaborator runs
    termStats.modify fun (a, b, c) => (a, b, c + 1)
    cutQueue.modify (·.extract 0 pieces)
    throwUnsupportedSyntax
  | some (e, thm) =>
    -- the scope is over: drop what it piled up (the metavariable context was put back by `withNewMCtxDepth`)
    modifyThe Meta.State fun s => { s with cache := savedCache }
    modifyThe Term.State fun s => { s with
      mvarErrorInfos := savedTerm.mvarErrorInfos, mvarArgNames := savedTerm.mvarArgNames,
      syntheticMVars := savedTerm.syntheticMVars }
    termStats.modify fun (a, b, c) => (a + 1, if thm then b + 1 else b, c)
    if (← termLog.get) then
      IO.eprintln s!"frugal: scope at {p.byteIdx}..{q.byteIdx} ({stx.getKind}){if thm then ", auxiliary theorem" else ""}"
    if (← splitArmed.get) then
      if let .const n _ := e.getAppFn then
        if let .str _ s := n then
          if s.startsWith "_term_" || s.startsWith "_stmt_" then
            -- replaceable: no local variables, and the range is a whole term of the text (the parser's own syntax,
            -- or exactly a large bracket or the inside of one; a macro's output carries its input's range)
            let canon := (stx.getPos? (canonicalOnly := true)).isSome && (stx.getTailPos? (canonicalOnly := true)).isSome
            let range ← if !e.isConst then pure none
              else if canon || (← bracketed (← getFileMap).source p.byteIdx q.byteIdx) then pure (some (p.byteIdx, q.byteIdx))
              else pure none
            splitMade.modify (·.push (n, s.startsWith "_stmt_", range))
            if (← termLog.get) then
              IO.eprintln s!"frugal: piece {n} at {p.byteIdx}..{q.byteIdx}: {if range.isSome then "replaceable" else if e.isConst then "not a whole term of the text" else "takes local variables"} ({stx.getKind}, head {repr (stx.getHeadInfo.getPos?.map (·.byteIdx))})"
            splitSeen.modify (· + 1)
            let every ← splitEvery.get
            let over : Bool ← if every > 0 then pure (decide ((← splitSeen.get) ≥ every))
              else splitNowMB (← splitMB.get)
            if over && (← splitMade.get).any (·.2.2.isSome) then
              -- stop the command here: an interrupt, which no elaborator catches (`Core.tryCatch`)
              splitEnv.set (some (← getEnv))
              throwInterruptException
    return e

local syntax (name := frugalIfConst) "frugal_if_const " ident " then " command " else " command : command
@[command_elab frugalIfConst] private def elabFrugalIfConst : Command.CommandElab
  | `(frugal_if_const $c:ident then $t:command else $e:command) => do
    if (← getEnv).contains c.getId then Command.elabCommand t else Command.elabCommand e
  | _ => throwUnsupportedSyntax

open Lean.Elab.Term in
frugal_if_const Lean.KeyedDeclsAttribute.builtinsRef then
/-- Puts `termScope` in front of every built-in term elaborator (Lean >= v4.38). -/
unsafe def installTermScope : IO Unit := do
  let entries ← termElabAttribute.builtinsRef.get
  let mut seen : NameSet := {}
  for e in entries do
    if !seen.contains e.key then
      seen := seen.insert e.key
      KeyedDeclsAttribute.addBuiltin termElabAttribute e.key `Frugal.termScope termScope
else
/-- Puts `termScope` in front of every built-in term elaborator (Lean <= v4.37). -/
unsafe def installTermScope : IO Unit := do
  let table ← termElabAttribute.tableRef.get
  let kinds := table.fold (init := #[]) fun acc k _ => acc.push k
  for k in kinds do
    KeyedDeclsAttribute.addBuiltin termElabAttribute k `Frugal.termScope termScope

open Lean.Elab.Term in
/-- Before the header is processed: the parser of categories is ours, the placeholder has an elaborator, and the
brackets of this file are known. -/
unsafe def installLazy (input : String) (min : Nat) : IO Unit := do
  lazyRegions.set (scanBrackets input min)
  let orig ← Parser.categoryParserFnRef.get
  Parser.categoryParserFnRef.set (lazyCategoryParserFn orig)
  KeyedDeclsAttribute.addBuiltin termElabAttribute `Frugal.lazy `Frugal.elabLazy elabLazy
  lazyOn.set true

/-- Runs in front of Lean's elaborator of declarations, only to note whether this one is a `theorem`. -/
unsafe def installDeclarationNote : IO Unit :=
  KeyedDeclsAttribute.addBuiltin Command.commandElabAttribute ``Lean.Parser.Command.declaration `Frugal.noteDeclaration
    (fun stx => do
      let isThm := stx[1].getKind == ``Lean.Parser.Command.theorem
      cutInTheorem.set isThm
      -- where the theorem's body is: `theorem` declId declSig declVal; for `:= term` the term alone
      let val := stx[1][3]
      let body := if val.getKind == ``Lean.Parser.Command.declValSimple then val[1] else val
      termBody.set <| match isThm, body.getPos?, body.getTailPos? with
        | true, some a, some b => some (a.byteIdx, b.byteIdx)
        | _, _, _ => none
      let sig := stx[1][2]
      termSig.set <| match isThm, sig.getPos?, sig.getTailPos? with
        | true, some a, some b => some (a.byteIdx, b.byteIdx)
        | _, _, _ => none
      throwUnsupportedSyntax)

/- ## The pieces -/

open Lean.Elab.Tactic Lean.Meta in
/-- The proof of a piece: a goal of the placeholder's statement, the hypotheses introduced under their own names,
the rest of the script run on it. -/
def pieceTerm (p : Piece) : TermElabM Expr := do
  let ci ← getConstInfo p.axName
  let mvar ← mkFreshExprSyntheticOpaqueMVar ci.type
  let (_, g) ← mvar.mvarId!.introNP p.arity
  let rest ← Tactic.run g do
    runScript (some p.declName) p.steps p.start (some p.lastUse)
    Term.synthesizeSyntheticMVars (postpone := .no)
  unless rest.isEmpty do
    throwError "unsolved goals\n{goalsToMessageData rest}"
  let v ← instantiateMVars mvar
  if v.hasMVar then throwError "the proof still contains unknowns"
  if v.hasFVar then throwError "the proof is not closed"
  if v.hasSorry then throwError "the proof contains sorry"
  return v

def namePrefixes : Name → List Name
  | .anonymous => []
  | n@(.str q _) => n :: namePrefixes q
  | n@(.num q _) => n :: namePrefixes q

/-- `pieceTerm` in the scope the cut was made in: options, namespace, open declarations (with their scoped
instances and notations switched on again), universe names. -/
def pieceCmd (p : Piece) : Command.CommandElabM (Except String Expr) := do
  let savedDepth := (← get).maxRecDepth
  modify fun s => { s with maxRecDepth := maxRecDepth.get p.opts }
  let run : Command.CommandElabM (Except String Expr) := do
    try
      let v ← Command.liftTermElabM <| Term.withDeclName p.axName <| pieceTerm p
      return .ok v
    catch e =>
      return .error (← e.toMessageData.toString)
  let inScope : Command.CommandElabM (Except String Expr) := do
    pushScope
    for n in (namePrefixes p.ns).reverse do activateScoped n
    for od in p.openDecls.reverse do
      if let .simple n _ := od then activateScoped n
    tryFinally run popScope
  tryFinally
    (Command.withScope (fun sc => { sc with opts := p.opts, currNamespace := p.ns, openDecls := p.openDecls, levelNames := p.levelNames }) inScope)
    (modify fun s => { s with maxRecDepth := savedDepth })

/-- Does `e` reach one of `bad` through constants that did not exist before the command (`pre`)? A piece that
names its own declaration would otherwise get a proof that rests on itself. -/
partial def reachesCut (env pre : Environment) (bad : NameSet) (e : Expr) : Bool :=
  (go e.getUsedConstants.toList {}).1
where
  go : List Name → NameSet → Bool × NameSet
    | [], seen => (false, seen)
    | c :: cs, seen =>
      if seen.contains c || pre.contains c then go cs seen
      else if bad.contains c then (true, seen)
      else
        let seen := seen.insert c
        let more := match env.find? c with
          | some (.thmInfo v) => v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList
          | some (.defnInfo v) => v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList
          | some (.opaqueInfo v) => v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList
          | some ci => ci.type.getUsedConstants.toList
          | none => []
        match go more seen with
        | (true, seen) => (true, seen)
        | (false, seen) => go cs seen

/-- Where this process's text begins in the file, as Lean counts lines and columns (line 1, column 0 when it
read the whole file). Under pruning a process reads only its window (see "Pruned imports"), so the positions Lean
computes are within the window; `fixPos` turns them into positions in the file, for messages and for the
declaration ranges written into parts. -/
initialize posBase : IO.Ref (Nat × Nat) ← IO.mkRef (1, 0)

def fixPos (base : Nat × Nat) (p : Position) : Position :=
  if p.line ≤ 1 then { line := base.1, column := p.column + base.2 } else { line := p.line + base.1 - 1, column := p.column }

def msgText (m : Message) : IO String := do
  let b ← posBase.get
  if b == (1, 0) then m.toString else
  Message.toString { m with pos := fixPos b m.pos, endPos := m.endPos.map (fixPos b) }

/-- Positions in syntax carried from one process to the next (the `variable` binders and section attributes in
the scopes): moved by `f`, or dropped where `f` has none; the text they pointed into is not carried (before 12-04
it was: a cursor with a `variable` in force held a copy of the whole file). -/
partial def shiftInfo (f : Nat → Option Nat) : Syntax → Syntax
  | .node info k args => .node (g info) k (args.map (shiftInfo f))
  | .atom info v => .atom (g info) v
  | .ident info _ v pre => let t := toString v; .ident (g info) (Substring.Raw.mk t 0 t.rawEndPos) v pre
  | stx => stx
where
  g : SourceInfo → SourceInfo
    | .original _ p _ q | .synthetic p q _ =>
      match f p.byteIdx, f q.byteIdx with
      | some a, some b => .synthetic ⟨a⟩ ⟨b⟩
      | _, _ => .none
    | .none => .none

def shiftScopes (f : Nat → Option Nat) (scopes : List Command.Scope) : List Command.Scope :=
  scopes.map fun sc => { sc with
    varDecls := sc.varDecls.map fun b => ⟨shiftInfo f b.raw⟩
    attrs := sc.attrs.map fun a => ⟨shiftInfo f a.raw⟩ }

structure Cfg where
  budget    : Nat
  maxMB     : Nat
  maxPieces : Nat
  /-- have Lean's kernel check each piece's proof against its statement as soon as it is made -/
  kernel    : Bool

structure Drive where
  n          : Nat
  errors     : Bool
  finished   : Bool := false
  values     : Array (Name × Expr) := #[]
  pending    : Option Pending := none
  cmdsHere   : Nat := 0
  piecesHere : Nat := 0
  redone     : Nat := 0
  /-- the scope depth at which a `local` attribute, notation or instance was declared and is still in force:
  such entries are not written into compiled files, so no part may end while one is (see "Rolling parts") -/
  localDepth : Option Nat := none

abbrev DriveM := StateT Drive Frontend.FrontendM

def fget : Frontend.FrontendM Frontend.State := get
def fmodify (f : Frontend.State → Frontend.State) : Frontend.FrontendM Unit := modify f

/-- Elaborates one piece. Its proof, or why there is none. -/
def runPiece (cfg : Cfg) (p : Piece) (pre : Environment) (bad : NameSet) : Frontend.FrontendM (Except String Expr) := do
  cutQueue.set #[]
  cutDepth.set 1    -- the piece's script is the outermost sequence; sequences inside its steps are not cut
  cutInTheorem.set true
  termBody.set (some (0, 10 ^ 18))   -- a piece is the body of a theorem, all of it
  let r ← tryFinally (Frontend.runCommandElabM (pieceCmd p)) (cutDepth.set 0)
  let st ← fget
  let msgs := st.commandState.messages
  let texts ← msgs.toList.mapM fun m => (msgText m : IO String)
  fmodify fun s => { s with commandState := { s.commandState with messages := {}, infoState := { enabled := false } } }
  let firstError := (msgs.toList.zip texts).find? (·.1.severity matches .error) |>.map (·.2)
  match r with
  | .error e => return .error (firstError.getD e)
  | .ok v =>
    if let some t := firstError then return .error t
    let env := st.commandState.env
    if reachesCut env pre bad v then
      return .error "its proof would rest on the declaration it belongs to"
    if cfg.kernel then
      let some ci := env.find? p.axName | return .error "its statement is gone"
      match Kernel.check env {} v with
      | .error _ => return .error "Lean's kernel rejects its proof"
      | .ok ty =>
        match Kernel.isDefEq env {} ty ci.type with
        | .ok true => pure ()
        | _ => return .error "Lean's kernel finds that its proof proves something else"
    for t in texts do IO.eprint t
    return .ok v

/- Lean's per-declaration snapshots.

   For every declaration Lean keeps a private copy of the whole environment as it stood just after it
   (`Environment.localRealizationCtxMap`, filled by `enableRealizationsForConst`), so that helper constants derived
   from the declaration later ("realizations": equation lemmas, splitters, induction principles) come out the same
   whichever thread asks first. Each snapshot holds its own array of every extension's state: about 8 KB per
   declaration, which is where a file's memory and the size of the saved state go (measured: of 9.2 KB of state per
   one-line theorem, the kernel's part is 0.9 KB and the extensions' 0.6 KB; this map reaches the rest).

   Here commands run one after another in one thread, so the snapshots of THEOREMS are dropped: nothing is derived
   from a theorem the way equation lemmas are derived from a definition, and for the cached values that are
   (`Meta.realizeValue`) Lean's own documented fallback applies: without a snapshot the value is computed in the
   current environment. Should something ask to realize a *constant* for a theorem whose snapshot is gone, Lean
   reports an error ("enableRealizationsForConst must be called ... first") and the file fails here; it does not
   silently do something else. Definitions, inductive types, structures, instances keep their snapshots.
   FRUGAL_KEEP_SNAPSHOTS=1 turns this off.

   The fields are private, so the environment is looked at through a generated mirror structure `EnvFields`.
   Rather than hardcoding one Lean version's field list (which silently breaks when `Lean.Environment` gains
   fields across releases — e.g., 9 fields in v4.34 vs 15 fields in v4.37.1), the elaborator command below
   inspects `Lean.Environment`'s real LCNF constructor layout at compile time, generates `EnvFields` with the
   exact runtime representation, and fails compilation unless:
     1. `EnvFields` and `Lean.Environment` have byte-for-byte identical LCNF `ctorInfo` and `fieldInfo`;
     2. `localRealizationCtxMap` is an object slot whose projection type is `Environment → NameMap _`;
     3. `Lean.declRangeExt` and `_private.Lean.Namespace.0.Lean.namespacesExt` match the types expected by
        `moveRangesImpl`, `partIsGlobal`, and `partShared`. -/
section EnvAbiProof

private def frugalCtorFieldEq : Lean.Compiler.LCNF.CtorFieldInfo → Lean.Compiler.LCNF.CtorFieldInfo → Bool
  | .object i .., .object j .. => i == j
  | .usize i .., .usize j .. => i == j
  | .scalar s1 o1 .., .scalar s2 o2 .. => s1 == s2 && o1 == o2
  | .erased, .erased => true
  | _, _ => false

private def frugalDeclRangeExtName : Name := ``Lean.declRangeExt

private def frugalNamespacesExtName : Name :=
  (Name.str (Name.num (Name.str (Name.str (Name.str .anonymous "_private") "Lean") "Namespace") 0) "Lean").str "namespacesExt"

open Lean Elab Command Meta in
elab "frugal_gen_env_fields" : command => do
  let env ← getEnv
  let sinfo := getStructureInfo env ``Lean.Environment
  let some (.inductInfo ind) := env.find? ``Lean.Environment
    | throwError "frugal ABI guard: Lean.Environment is not an inductive type"
  let [ctorName] := ind.ctors
    | throwError "frugal ABI guard: Lean.Environment must have exactly one constructor"
  let some (.ctorInfo ctor) := env.find? ctorName
    | throwError "frugal ABI guard: missing constructor info for {ctorName}"
  unless ctor.numParams == 0 do
    throwError "frugal ABI guard: Lean.Environment constructor has unexpected params ({ctor.numParams})"
  let envLayout ← liftCoreM <| Lean.Compiler.LCNF.getCtorLayout ctorName
  if ctor.numFields != envLayout.fieldInfo.size || sinfo.fieldNames.size != envLayout.fieldInfo.size then
    throwError "frugal ABI guard: Lean.Environment field count mismatch (ctor={ctor.numFields}, fieldNames={sinfo.fieldNames.size}, layout={envLayout.fieldInfo.size})"
  let ctorFields ← liftTermElabM <| forallTelescopeReducing ctor.type fun xs _ => do
    let mut out : Array (Name × Expr) := #[]
    for x in xs do
      let ld ← x.fvarId!.getDecl
      out := out.push (ld.userName, ld.type)
    return out
  if ctorFields.size != envLayout.fieldInfo.size then
    throwError "frugal ABI guard: constructor telescope size ({ctorFields.size}) != layout size ({envLayout.fieldInfo.size})"
  let mut fieldStxs : Array (TSyntax `Lean.Parser.Command.structSimpleBinder) := #[]
  let mut localRealizationIdx : Option Nat := none
  -- IMPORTANT: iterate in `ctor` / `sinfo.fieldNames` order (`sinfo.fieldInfo` is sorted by `Name.quickLt`, NOT ctor order!).
  for i in [0:sinfo.fieldNames.size] do
    let fieldName := sinfo.fieldNames[i]!
    let (ctorParamName, ctorParamType) := ctorFields[i]!
    unless ctorParamName == fieldName do
      throwError "frugal ABI guard: field {i} name mismatch (sinfo.fieldNames={fieldName}, ctor={ctorParamName})"
    let fi := envLayout.fieldInfo[i]!
    let tyStx : Term ← match fi with
      | .object .. => `(NonScalar)
      | .usize .. => `(USize)
      | .scalar 1 .. => `(UInt8)
      | .scalar 2 .. => `(UInt16)
      | .scalar 4 .. => `(UInt32)
      | .scalar 8 .. => `(UInt64)
      | .scalar sz .. => throwError "frugal ABI guard: unsupported scalar size {sz} for field {fieldName}"
      | .erased => `(True)
      | _ => throwError "frugal ABI guard: unsupported LCNF field layout for field {fieldName}"
    if fieldName == `localRealizationCtxMap then
      match fi with
      | .object .. => pure ()
      | _ => throwError "frugal ABI guard: localRealizationCtxMap is not an object field"
      unless ctorParamType.isAppOf ``Lean.NameMap do
        throwError "frugal ABI guard: localRealizationCtxMap constructor type is not Lean.NameMap (got {ctorParamType})"
      localRealizationIdx := some i
    let fname := mkIdent fieldName
    fieldStxs := fieldStxs.push (← `(Lean.Parser.Command.structSimpleBinder| $fname:ident : $tyStx))
  let some lrIdx := localRealizationIdx
    | throwError "frugal ABI guard: Lean.Environment has no localRealizationCtxMap field"
  -- Verify `Lean.declRangeExt` and `_private.Lean.Namespace.0.Lean.namespacesExt` types for unsafeCast sites
  let some drInfo := env.find? frugalDeclRangeExtName
    | throwError "frugal ABI guard: missing {frugalDeclRangeExtName}"
  unless drInfo.type.isAppOfArity ``Lean.MapDeclarationExtension 1 &&
      drInfo.type.appArg!.isConstOf ``Lean.DeclarationRanges do
    throwError "frugal ABI guard: unexpected type for {frugalDeclRangeExtName}: {drInfo.type}"
  let some nsInfo := env.find? frugalNamespacesExtName
    | throwError "frugal ABI guard: missing {frugalNamespacesExtName}"
  unless nsInfo.type.isAppOfArity ``Lean.PersistentEnvExtension 3 &&
      nsInfo.type.getArg! 0 == mkConst ``Lean.Name &&
      nsInfo.type.getArg! 1 == mkConst ``Lean.Name do
    throwError "frugal ABI guard: unexpected type for {frugalNamespacesExtName}: {nsInfo.type}"
  let structId := mkIdent `EnvFields
  let cmd ← `(command| structure $structId:ident where
    $[$fieldStxs]*)
  elabCommand cmd
  -- Compile-time proof that `EnvFields` has the exact same field order and LCNF layout as `Lean.Environment`
  let env' ← getEnv
  let fullName := (← getCurrNamespace) ++ `EnvFields
  let some (.inductInfo mirrorInd) := env'.find? fullName
    | throwError "frugal ABI guard: failed to elaborate generated {fullName}"
  let [mirrorCtor] := mirrorInd.ctors
    | throwError "frugal ABI guard: EnvFields must have exactly one constructor"
  let mirrorSinfo := getStructureInfo env' fullName
  unless mirrorSinfo.fieldNames == sinfo.fieldNames && mirrorSinfo.fieldNames[lrIdx]? == some `localRealizationCtxMap do
    throwError "frugal ABI guard: EnvFields fieldNames order mismatch"
  let mirrorLayout ← liftCoreM <| Lean.Compiler.LCNF.getCtorLayout mirrorCtor
  let ci1 := envLayout.ctorInfo
  let ci2 := mirrorLayout.ctorInfo
  unless ci1.cidx == ci2.cidx && ci1.size == ci2.size && ci1.usize == ci2.usize && ci1.ssize == ci2.ssize do
    throwError "frugal ABI guard: ctorInfo mismatch (Environment={ci1.size}/{ci1.usize}/{ci1.ssize}, EnvFields={ci2.size}/{ci2.usize}/{ci2.ssize})"
  unless envLayout.fieldInfo.size == mirrorLayout.fieldInfo.size &&
      (envLayout.fieldInfo.zip mirrorLayout.fieldInfo).all (fun (a, b) => frugalCtorFieldEq a b) do
    throwError "frugal ABI guard: fieldInfo mismatch between Lean.Environment and generated EnvFields"

frugal_gen_env_fields

end EnvAbiProof

unsafe def dropTheoremSnapshotsImpl (env : Environment) : Environment × Nat :=
  let f : EnvFields := unsafeCast env
  let m : NameMap NonScalar := unsafeCast f.localRealizationCtxMap
  let m' := m.foldl (init := m) fun acc n _ =>
    match env.find? n with
    | some (.thmInfo _) => acc.erase n
    | _ => acc
  if m'.size == m.size then (env, m.size)
  else (unsafeCast { f with localRealizationCtxMap := unsafeCast m' }, m'.size)

/-- The environment without the snapshots of its theorems, and how many snapshots are left. -/
@[implemented_by dropTheoremSnapshotsImpl]
opaque dropTheoremSnapshots (env : Environment) : Environment × Nat

initialize dropSnapshots : IO.Ref Bool ← IO.mkRef true
/-- the command count at which the snapshots are looked through again: each look costs time in proportion to
the snapshots kept, so the next one comes after a quarter as many commands as were kept (at least 32) -/
initialize nextDrop : IO.Ref Nat ← IO.mkRef 0

partial def anyAtom (p : String → Bool) : Syntax → Bool
  | .atom _ v => p v
  | .node _ _ args => args.any (anyAtom p)
  | _ => false

/-- whether this file is written as a chain of parts (FRUGAL_ROLL=1) -/
initialize rollOn : IO.Ref Bool ← IO.mkRef false

/-- this process loaded only the earlier parts its window names (FRUGAL_PRUNE=1, see "Pruned imports"); any error,
or a window end where no part may end, sends the window to a full load instead -/
initialize pruneOn : IO.Ref Bool ← IO.mkRef false
/-- the byte where this process's window ends (0: no window) -/
initialize windowEnd : IO.Ref Nat ← IO.mkRef 0
/-- set at the first error under a pruned load: the process stops and keeps nothing -/
initialize pruneAbort : IO.Ref Bool ← IO.mkRef false
/-- whether this process ran a command other than a declaration or a scope command (see `isNeutral`) -/
initialize nonNeutral : IO.Ref Bool ← IO.mkRef false

/-- A command that changes no parser and no state shared by later declarations except through the declarations it
adds: a declaration (its own attributes go with it), a `mutual` block, and the scope commands. Everything else
(`attribute`, `notation`, `syntax`, `macro`, `export`, `instance` priorities set from outside, `#eval`, any command a
library adds) ends a planned window and marks its part as one that every later process loads. -/
partial def isNeutral (stx : Syntax) : Bool :=
  let k := stx.getKind
  if k == ``Lean.Parser.Command.in then isNeutral stx[0] && isNeutral stx[2]
  else k == ``Lean.Parser.Command.declaration || k == ``Lean.Parser.Command.mutual ||
    k == ``Lean.Parser.Command.variable || k == ``Lean.Parser.Command.universe || isScopeCmd stx ||
    k == ``Lean.Parser.Command.eoi
where
  isScopeCmd (stx : Syntax) : Bool :=
    let k := stx.getKind
    k == ``Lean.Parser.Command.namespace || k == ``Lean.Parser.Command.section || k == ``Lean.Parser.Command.end ||
    k == ``Lean.Parser.Command.open || k == ``Lean.Parser.Command.set_option

/- ## A command split across processes

   FRUGAL_SPLIT=1 (NOTEBOOK 6.y). One command keeps everything it elaborates until it ends, so a command bigger
   than a machine cannot finish in one process, and Lean cannot save a process in the middle of a term. Term scopes
   finish big sub-terms bottom-up as declarations of their own (`_term_k`, `_stmt_k`). When the process passes its
   budget right after such a piece, the command is stopped (an interrupt), and:
   * a part is written: the environment from before the command, plus the pieces it finished, added again in the
     order made (a piece needing anything else the stopped command made fails to add and is left out, with
     whatever needs it), statement pieces reducible again. Nothing else of the stopped command is kept, so the
     names Lean generates come out the same when it runs again;
   * each largest finished piece that took no local variables and whose syntax is the parser's own is overwritten in
     the text, byte for byte, by `_root_.<its name>` then spaces (line breaks kept): the same length, so every
     offset, cursor and line number stays valid. The text read from then on is that overlay (`<state>.text`); the
     source id stays the original's;
   * the cursor is saved at the start of the command and the process ends (75). The next process loads the part
     and runs the command again: the pieces are names now, and the command is smaller. It may split again.
   A split that would replace nothing is refused and the command runs on in one process, as before. A wrong
   replacement can only make the command fail (then it runs again without scopes, as any failing command does): a
   statement piece is what the original text elaborated to, a proof piece any proof of the same statement, and the
   unmodified checker and the join check everything as always. Only with no window (FRUGAL_PRUNE off). -/

open Lean.Elab.Command in
/-- The part's environment after a split: `pre` plus the pieces made, in order; the names that were added. -/
def addPieces (made : Array (Name × Bool × Option (Nat × Nat))) (src : Environment) : CommandElabM NameSet := do
  let mut ok : NameSet := {}
  for (n, isStmt, _) in made do
    let some ci := src.find? n | continue
    let decl : Option Declaration := match ci with
      | .thmInfo v => some (.thmDecl v)
      | .defnInfo v => some (.defnDecl v)
      | _ => none
    let some decl := decl | continue
    let r ← liftCoreM <| observing do
      addDecl decl
      if isStmt then setReducibilityStatus n .reducible
    if r matches .ok _ then ok := ok.insert n
  return ok

/-- the largest of the ranges (those inside no other), in text order -/
def outermost (rs : Array (Nat × Nat × Name)) : Array (Nat × Nat × Name) := Id.run do
  let sorted := rs.qsort fun (a, b, _) (c, d, _) => a < c || (a == c && b > d)
  let mut out : Array (Nat × Nat × Name) := #[]
  for r in sorted do
    match out.back? with
    | some (_, e, _) => if r.1 ≥ e then out := out.push r
    | none => out := out.push r
  return out

/-- Runs the next command of the file. If its declaration was cut, its pieces become `pending`. -/
def stepCommand (cut : Bool) : DriveM Unit := do
  let pre ← fget
  splitMade.set #[]
  splitEnv.set none
  splitArmed.set ((← splitOn.get) && (← get).pending.isNone && (← get).localDepth.isNone)
  cutQueue.set #[]
  cutDepth.set 0
  cutOn.set cut
  cutInTheorem.set false
  termBody.set none
  termActive.set #[]
  -- a split stops the command with an interrupt, which Lean's command loop passes on as an IO error
  let mut finished ← try Frontend.processCommand catch ex => do
    if (← splitEnv.get).isSome then pure false else throw ex
  splitArmed.set false
  if let some stopped ← splitEnv.get then
    splitEnv.set none
    let made ← splitMade.get
    fmodify fun s => { s with
      commandState := pre.commandState, parserState := pre.parserState, cmdPos := pre.parserState.pos, commands := #[] }
    let ok ← Frontend.runCommandElabM (addPieces made stopped)
    let ranges := outermost <| made.filterMap fun (n, _, r) => match r with
      | some (a, b) => if ok.contains n && (toString n).length + 7 ≤ b - a then some (a, b, n) else none
      | none => none
    if ranges.isEmpty then
      -- nothing to replace: no progress, so no split; the command runs on in one process, as before
      fmodify fun s => { s with
        commandState := pre.commandState, parserState := pre.parserState, cmdPos := pre.parserState.pos, commands := #[] }
      IO.eprintln "frugal: a split would replace nothing; the command runs on in one process"
      finished ← Frontend.processCommand
    else
      fmodify fun s => { s with commandState := { s.commandState with messages := {}, infoState := { enabled := false } } }
      splitRanges.set ranges
      IO.eprintln s!"frugal: command split after {made.size} pieces ({ok.size} kept, {ranges.size} replaced in the text)"
      return
  let mut st ← fget
  if ((← termBytes.get) > 0 || (← lazyBytes.get) > 0) && st.commandState.messages.hasErrors then
    -- An error with term scopes or lazy parsing on: the command is run again without them, from the state
    -- before it, so that what is reported (and what is kept of a declaration with errors) is stock's.
    fmodify fun s => { s with
      commandState := pre.commandState, parserState := pre.parserState, cmdPos := pre.parserState.pos, commands := #[] }
    cutQueue.set #[]
    termOff.set true
    lazyOn.set false
    finished ← Frontend.processCommand
    st ← fget
    termOff.set false
    lazyOn.set ((← lazyBytes.get) > 0)
    termRedone.modify (· + 1)
  let msgs := st.commandState.messages
  let texts ← msgs.toList.mapM fun m => (msgText m : IO String)
  let depth := st.commandState.scopes.length
  -- `… in <command>` opens a section for that one command only: a `local` inside it ends with the command
  let hasLocal := st.commands.any fun c => !c.isOfKind ``Lean.Parser.Command.in && anyAtom (· == "local") c
  let ld := (← get).localDepth
  let ld' : Option Nat :=
    if hasLocal then some (min depth (ld.getD depth))
    else ld.bind fun l => if depth < l then none else some l
  modify fun d => { d with localDepth := ld' }
  fmodify fun s => { s with
    commands := #[],
    commandState := { s.commandState with messages := {}, infoState := { enabled := false } } }
  -- a cut whose placeholder is not in the environment was undone with it (an `example`, a branch that failed)
  let queue := (← cutQueue.get).filter (st.commandState.env.contains ·.axName)
  cutQueue.set #[]
  cutOn.set true
  modify fun d => { d with n := d.n + 1, finished, cmdsHere := d.cmdsHere + 1 }
  if (← dropSnapshots.get) && (← get).n ≥ (← nextDrop.get) then
    let (env, kept) := dropTheoremSnapshots (← fget).commandState.env
    fmodify fun s => { s with commandState := { s.commandState with env } }
    nextDrop.set ((← get).n + max 32 (kept / 4))
  unless st.commands.all isNeutral do nonNeutral.set true
  if msgs.hasErrors && (← pruneOn.get) then
    -- under a pruned load an error may only mean a part that was not loaded: say nothing, keep nothing
    pruneAbort.set true
    return
  if queue.isEmpty || msgs.hasErrors then
    for t in texts do IO.eprint t
    if msgs.hasErrors then modify fun d => { d with errors := true }
  else
    modify fun d => { d with pending := some {
      preCmd := pre.commandState, preParser := pre.parserState, queue, valuesAt := d.values.size,
      cuts := queue.map (·.axName), held := texts.toArray } }

/-- Elaborates the pending pieces. False if it stopped for the budget with pieces left. -/
partial def drain (cfg : Cfg) : DriveM Bool := do
  let d ← get
  let some pd := d.pending | return true
  if h : 0 < pd.queue.size then
    if d.piecesHere ≥ cfg.maxPieces then return false
    if cfg.maxMB > 0 && d.piecesHere + d.cmdsHere > 0 then
      if (← residentMB) > cfg.maxMB then return false
    let p := pd.queue[0]
    let waiting := pd.queue.extract 1 pd.queue.size
    -- the cuts of this command that have a proof already, and this one: none may come back in this proof
    let bad := pd.cuts.foldl (init := ({} : NameSet)) fun s c =>
      if waiting.any (·.axName == c) then s else s.insert c
    let t0 ← IO.monoMsNow
    let r ← runPiece cfg p pd.preCmd.env bad
    if (← cutLog.get) then
      -- for the log only: what `ps` says this process holds (mapped files included), where /proc is missing
      let rss ← try
          let out ← IO.Process.output { cmd := "ps", args := #["-o", "rss=", "-p", toString (← IO.Process.getPID)] }
          pure (out.stdout.trimAscii.toString.toNat?.getD 0 / 1024)
        catch _ => pure 0
      IO.eprintln s!"frugal: piece {p.axName} from step {p.start / 2 + 1}: {(← IO.monoMsNow) - t0} ms; process holds {rss} MB"
    match r with
    | .ok v =>
      let env := (← fget).commandState.env
      let more := (← cutQueue.get).filter (env.contains ·.axName)
      cutQueue.set #[]
      modify fun d => { d with
        values := d.values.push (p.axName, v), piecesHere := d.piecesHere + 1,
        pending := some { pd with queue := waiting ++ more, cuts := pd.cuts ++ more.map (·.axName) } }
      drain cfg
    | .error why =>
      cutQueue.set #[]
      let first := ((why.splitOn "\n").filter (· != "")).headD ""
      IO.eprintln s!"frugal: piece {p.axName} failed ({first}); compiling {p.declName} again without cuts"
      fmodify fun s => { s with commandState := pd.preCmd, parserState := pd.preParser, cmdPos := pd.preParser.pos, commands := #[] }
      modify fun d => { d with
        n := d.n - 1, cmdsHere := d.cmdsHere - 1, values := d.values.extract 0 pd.valuesAt, pending := none, redone := d.redone + 1 }
      stepCommand (cut := false)
      return true
  else
    for t in pd.held do IO.eprint t
    modify fun d => { d with pending := none }
    return true

/-- Runs commands (and their pieces) until the file ends (true) or the budget is passed (false). -/
partial def drive (cfg : Cfg) : DriveM Bool := do
  unless (← drain cfg) do return false
  if (← pruneAbort.get) then return false
  let d ← get
  if d.finished then return true
  let we ← windowEnd.get
  -- a window end is honoured once this process has run a command (no process ever stops having done nothing)
  if we > 0 && d.cmdsHere > 0 && (← fget).parserState.pos.byteIdx ≥ we then return false
  let safe := !(← rollOn.get) || (d.pending.isNone && d.localDepth.isNone)
  if d.cmdsHere ≥ cfg.budget && (safe || d.cmdsHere ≥ 2 * cfg.budget) then return false
  if cfg.maxMB > 0 && d.n % 8 == 7 then
    let mb ← residentMB
    if mb > cfg.maxMB && (safe || mb > 2 * cfg.maxMB) then return false
  stepCommand (cut := true)
  unless (← splitRanges.get).isEmpty do return false
  drive cfg

/- ## Writing the module -/

@[extern "lean_environment_add"]
opaque kernelEnvAdd (env : Kernel.Environment) (cinfo : ConstantInfo) : Kernel.Environment

@[extern "lean_elab_environment_update_base_after_kernel_add"]
opaque envWithKernelEnv (env : Environment) (kenv : Kernel.Environment) (decl : Declaration) : Environment

/-- a declaration-range entry, with its lines and columns moved from the window to the file -/
unsafe def moveRangesImpl (b : Nat × Nat) (e : EnvExtensionEntry) : EnvExtensionEntry :=
  let (n, r) : Name × DeclarationRanges := unsafeCast e
  let mv (d : DeclarationRange) : DeclarationRange :=
    { d with pos := fixPos b d.pos, endPos := fixPos b d.endPos,
             charUtf16 := if d.pos.line ≤ 1 then d.charUtf16 + b.2 else d.charUtf16,
             endCharUtf16 := if d.endPos.line ≤ 1 then d.endCharUtf16 + b.2 else d.endCharUtf16 }
  unsafeCast (n, ({ range := mv r.range, selectionRange := mv r.selectionRange } : DeclarationRanges))

@[implemented_by moveRangesImpl]
opaque moveRanges (b : Nat × Nat) (e : EnvExtensionEntry) : EnvExtensionEntry

local syntax (name := frugalIfIrFapMod) "frugal_if_ir_fap_mod " "then " command " else " command : command
@[command_elab frugalIfIrFapMod] private def elabFrugalIfIrFapMod : Command.CommandElab
  | `(frugal_if_ir_fap_mod then $t:command else $e:command) => do
    match (← getEnv).find? ``Lean.IR.Expr.fap with
    | some (.ctorInfo ci) =>
      if ci.numFields == 3 then Command.elabCommand t
      else if ci.numFields == 2 then Command.elabCommand e
      else throwError "frugal IR guard: unexpected Lean.IR.Expr.fap arity {ci.numFields}"
    | _ => throwError "frugal IR guard: Lean.IR.Expr.fap is not a constructor"
  | _ => throwUnsupportedSyntax

frugal_if_ir_fap_mod then
/-- In Lean >= v4.38, IR call sites (`fap`/`pap`) record the callee's declaring module name so the
interpreter can look up auxiliary declarations (e.g. `_closed_*` in notations/macros) via
`lean_ir_find_env_decl_in`. Rolling parts compile with `mainModule` so private/hygienic names match
stock Lean, then switch `env.setMainModule pname` when writing `M._frugal.pNNNNNN.olean`; retargeting
intra-module `oldMod` call targets to `newMod` keeps interpreter lookups valid in later parts and
downstream importers. -/
partial def retargetIRModule (env : Environment) (oldMod newMod : Name) : Environment :=
  if oldMod == newMod then env
  else
    PersistentEnvExtension.modifyState IR.declMapExt env fun (entries, s) =>
      if entries.isEmpty then (entries, s)
      else
        let entries' := entries.map fun
          | .fdecl f xs ty body info => .fdecl f xs ty (retargetBody body) info
          | d => d
        let s' := entries'.foldl (fun m d => m.insert d.name d) s
        (entries', s')
where
  retargetExpr : IR.Expr → IR.Expr
    | .fap c ys m => .fap c ys (if m == oldMod then newMod else m)
    | .pap c ys m => .pap c ys (if m == oldMod then newMod else m)
    | e => e
  retargetBody : IR.FnBody → IR.FnBody
    | .vdecl x ty e b => .vdecl x ty (retargetExpr e) (retargetBody b)
    | .jdecl j xs v b => .jdecl j xs (retargetBody v) (retargetBody b)
    | .set x i y b => .set x i y (retargetBody b)
    | .setTag x cidx b => .setTag x cidx (retargetBody b)
    | .uset x i y b => .uset x i y (retargetBody b)
    | .sset x i off y ty b => .sset x i off y ty (retargetBody b)
    | .inc x n c p b => .inc x n c p (retargetBody b)
    | .dec x n c p b => .dec x n c p (retargetBody b)
    | .del x b => .del x (retargetBody b)
    | .case tid x xty cs => .case tid x xty (cs.map fun
        | .ctor info b => .ctor info (retargetBody b)
        | .default b => .default (retargetBody b))
    | b@(.ret _) | b@(.jmp ..) | b@(.unreachable) => b
else
/-- On Lean <= v4.37, `IR.Expr.fap`/`pap` carry no module name, so nothing needs retargeting. -/
def retargetIRModule (env : Environment) (_oldMod _newMod : Name) : Environment := env

/-- Writes the compiled module with every `._cut_<k>` placeholder turned into a theorem with the same name,
universe parameters and statement, and the piece's proof as its value. No such axiom is written.

Done on the environment and not on the list `mkModuleData` returns, because Lean derives more than the list of
constants from the kernel environment at this point (since 4.3x: the precomputed "axioms used by each
declaration", which `#print axioms` in an importing file reads instead of walking the proofs). The two `extern`s
are the functions Lean's own kernel bridge calls: `Kernel.Environment.add` (insert a constant, here over the
axiom of the same name) and `Environment.updateBaseAfterKernelAdd` (make that kernel environment the checked
one). The working environment is not changed. -/
def writeModuleWith (env : Environment) (fname : System.FilePath) (values : Array (Name × Expr))
    (imports? : Option (Array Import) := none) : IO (Array (Name × Array EnvExtensionEntry)) := do
  -- with `imports?`: the module is written with that import list instead of what this process loaded (only for
  -- files outside Lean's module system; see "Pruned imports"), and its extension entries are returned
  let write (env : Environment) : IO (Array (Name × Array EnvExtensionEntry)) := do
    match imports? with
    | some is =>
      if env.header.isModule then
        writeModule env fname
        return #[]
      let data ← mkModuleData env
      let b ← posBase.get
      let entries := if b == (1, 0) then data.entries else data.entries.map fun (ext, es) =>
        if toString ext == "Lean.declRangeExt" then (ext, es.map (moveRanges b)) else (ext, es)
      -- Use `saveModuleDataParts` (single part) instead of raw `saveModuleData` so Lean v4.37+ populates
      -- `constTrie?`/`extraConstTrie?` (via `ModuleData.setupTries`) automatically on all Lean versions.
      saveModuleDataParts env.mainModule #[(fname, { data with imports := is, entries })]
      return entries
    | none =>
      writeModule env fname
      return #[]
  if values.isEmpty then
    return (← write env)
  let kenv := env.toKernelEnv
  let mut kenv' := kenv
  for (name, value) in values do
    match kenv.find? name with
    | some (.axiomInfo a) =>
      kenv' := kernelEnvAdd kenv' (.thmInfo { name, levelParams := a.levelParams, type := a.type, value, all := [name] })
    | _ => throw <| IO.userError s!"frugal: {name} is not a placeholder of this module"
  let have_ : NameSet := values.foldl (init := {}) fun s (n, _) => s.insert n
  let left : Array Name := kenv.constants.foldStage2 (fun (acc : Array Name) n c =>
    if c matches .axiomInfo _ then (if isCutName n && !have_.contains n then acc.push n else acc) else acc) #[]
  unless left.isEmpty do
    throw <| IO.userError s!"frugal: placeholders without a proof: {left}"
  let dummy : Declaration := .axiomDecl { name := `_frugal.none, levelParams := [], type := mkSort Level.zero, isUnsafe := false }
  write (envWithKernelEnv env kenv' dummy)


/- ## Rolling parts

FRUGAL_ROLL=1. A long file is not kept whole until its end, and no snapshot of everything so far is saved. At each
pause, what was made since the last pause is written as an ordinary compiled module of its own, `M._frugal.p<k>`
(M the file's module), whose imports are the file's imports and the earlier parts. The next process loads the
parts the way Lean loads any library (mapped from disk, not held), and carries on from a small *cursor*: where
in the file, the scopes (namespaces, sections, options, variables, universe names, opened namespaces) and the
name generators. At the end the file's own module M imports every part and holds the last stretch.

Why the parts are exact: Lean writes a module from what was added after its imports (constants and attribute
entries alike), so a part holds what its stretch of the file added, no more and no less. Every process runs with
M as its main module, so `private` names and generated names are the ones one long run gives; a part is saved
under its own name only for its file's address range. Scopes are entered again on resume the way the `namespace`
and `open` commands enter them. `local` entries are never written to compiled files, so a part never ends while
one is in force (`Drive.localDepth`), nor while a cut declaration still has pieces waiting; at the budget the
file goes on to the next point where a part may end, up to twice the budget, and past that saves a snapshot as
before (and stops rolling for the rest of the file).

Memory per process: the budget plus what the loaded parts' pages cost the system (mapped, droppable). Disk: the
parts, which are the compiled output itself. There is no snapshot and no final write of the whole file. -/

def partName (main : Name) (k : Nat) : Name :=
  let s := toString k
  .str (.str main "_frugal") ("p" ++ "".pushn '0' (6 - s.length) ++ s)

/-- the directory a module's compiled file hangs from: `<root>/A/B.olean` for `A.B` -/
def moduleRoot (olean : System.FilePath) (main : Name) : System.FilePath := Id.run do
  let mut r := olean
  for _ in [0:main.components.length] do
    r := r.parent.getD "."
  return r

structure Cursor where
  scopes         : List Command.Scope
  usedQuotCtxts  : NameSet
  nextMacroScope : Nat
  maxRecDepth    : Nat
  ngen           : NameGenerator
  auxDeclNGen    : DeclNameGenerator
  parserState    : Parser.ModuleParserState
  done           : Nat
  errors         : Bool
  parts          : Nat
  source         : UInt64
  nextCut        : Nat
  redone         : Nat
  finished       : Bool
  localDepth     : Option Nat
  /-- line and column (as Lean counts them) of `parserState.pos`, which is a byte of the whole file -/
  line           : Nat := 1
  col            : Nat := 0

def cursorFile (state : System.FilePath) : System.FilePath := state.addExtension "cursor"

/-- Saves the cursor on its own, pointing into no other file: whatever it holds of the loaded modules is copied
into it (scopes, names, options: small). So a cursor reads back whatever a later process has loaded, which differs
from one process to the next under pruned and sliced imports (a fallback loads everything, the next process only a
slice). `<cursor>.base` says 0: the number of files it was saved against. -/
unsafe def saveCursor (state : System.FilePath) (k : Nat) (mapped : Array CompactedRegion) (c : Cursor) : IO Unit := do
  let f := cursorFile state
  -- kept clear of everything this process has mapped, so it maps at its own address beside them
  let others ← mapped.mapM fun r => do
    let b ← headerBase r.filePath
    pure (b, b + r.size.toUInt64)
  for j in [0:64] do
    let key := Name.mkNum (Name.mkNum `_frugal.cursor k) j
    let compactor ← CompactedRegion.save f key c #[] none (allowClosures := true)
    Runtime.forget compactor
    let a ← headerBase f
    let e := a + (← f.metadata).byteSize
    unless others.any fun (b, g) => a < g && b < e do
      IO.FS.writeFile (f.addExtension "base") "0"
      return
  throw <| IO.userError "frugal: no key in 64 gives the cursor an address range clear of the files it is loaded beside"

unsafe def loadCursor (state : System.FilePath) : IO Cursor := do
  let f := cursorFile state
  let n := (← IO.FS.readFile (f.addExtension "base")).trimAscii.toString.toNat!
  unless n == 0 do
    throw <| IO.userError s!"frugal: the cursor was saved against {n} other files (an older front end)"
  let (c, _) ← CompactedRegion.read (α := Cursor) f #[]
  return c

/-- Enters the scopes again in the scoped extensions, as `namespace`, `section` and `open` did: one level per
scope below the outermost, the namespace of each scope that changed it, and every opened namespace. -/
def replayScopes (env : Environment) (scopes : List Command.Scope) : IO Environment := do
  let exts ← scopedEnvExtensionsRef.get
  let mut env := env
  let mut prev : Option Command.Scope := none
  for sc in scopes.reverse do
    if let some p := prev then
      for ext in exts do env := ext.pushScope env
      if sc.currNamespace != p.currNamespace then
        for ext in exts do env := ext.activateScoped env sc.currNamespace
    for od in sc.openDecls do
      if let .simple ns _ := od then
        for ext in exts do env := ext.activateScoped env ns
    prev := some sc
  return env


/- ## Pruned imports

FRUGAL_PRUNE=1, with FRUGAL_ROLL=1 and the driver (driver.py) starting the processes. Loading every earlier part
costs memory in proportion to everything before; here a process loads only what its stretch of the file can use.

* Each part is marked **global** or **plain** when written. Plain: every command in it was a declaration or a scope
  command (`isNeutral`), every extension entry it carries is one Lean keeps per declaration of that same part
  (`plainExts`), and it registers no namespace that was new. Everything else is global: instances, simp sets,
  notations, macros, attributes set from outside, anything a library adds. Global parts are always loaded, so the
  parser and every shared table are exactly as in one long run.
* A plain part is written importing only the file's imports and the parts that define a constant its own
  statements and definitions mention (`partImports`), not the parts its proofs used: loading it loads its meaning,
  not its history.
* **Plan** (no `.load` file): the process loads the file's imports and the global parts, reads ahead from the
  cursor without elaborating declarations (scope commands are run, so the parser sees what it will see), up to
  FRUGAL_WINDOW commands (default 20000), or through the first command that is not neutral. It writes every word of
  that stretch that could be a name component (`textKeys`, by Lean's own identifier characters) to `.want`, and
  exits 76. The driver looks every word up in an index of the names the parts define (by last component, so every
  candidate in every namespace is found: what is ambiguous stays ambiguous) and writes the part numbers to `.load`.
* **Run** (`.load` lists parts): the process loads the file's imports, the global parts and the listed parts (and
  so their statement imports), and elaborates exactly the window. The first error, or a window end where no part
  may end, stops it with nothing kept and `.load` set to `all`: the window then runs with every part loaded, which
  is the plain rolling of "Rolling parts". So a pruned load can only ever be slower, never give another answer.
  A tactic that searches the whole environment (`exact?` and the like) sends its window to a full load at once.
* The file's own module imports every part, as before.
* Commit. A process under pruning writes its part, but its cursor, part count and position only as `<state>.next.*`;
  the driver checks the quotation contexts the window took (`quotName`) against all earlier ones, and only then
  makes them the state (or has the window run again, with the clashing ones given). The last process writes the
  module and leaves the state for the driver to check and remove. -/

/-- Tactics that look through every constant in the environment: a window that mentions one is run with every
part loaded. -/
def fullLoadWords : Array String :=
  #["exact?", "apply?", "rw?", "rw_search", "hint", "library_search", "suggest", "observe", "observe?"]

/-- Every word from byte `p` to byte `q` of `src` that could be a component of an identifier there: maximal runs of
Lean's identifier characters that start where an identifier may start, `«…»` whole, and each run also without a
trailing `!` or `?`. A superset of what any identifier in that text can refer to, so a pruned load misses no name
(text in comments and strings only adds words). -/
def textKeys (src : String) (p q : Nat) : Std.HashSet String := Id.run do
  -- read in place, one character at a time: the stretch can be one command of hundreds of megabytes, and a copy
  -- as a list of characters takes about 30 bytes a byte (bigproof 1e7, 12-05: 13 GB in the plan process)
  let q := min q src.utf8ByteSize
  let mut keys : Std.HashSet String := {}
  let mut i : String.Pos.Raw := ⟨p⟩
  while i.byteIdx < q do
    let c := String.Pos.Raw.get src i
    if c == '«' then
      i := String.Pos.Raw.next src i
      let s := i
      while i.byteIdx < q && String.Pos.Raw.get src i != '»' do i := String.Pos.Raw.next src i
      keys := keys.insert (Substring.Raw.mk src s i).toString
      if i.byteIdx < q then i := String.Pos.Raw.next src i
    else if isIdFirst c then
      let s := i
      while i.byteIdx < q && isIdRest (String.Pos.Raw.get src i) do i := String.Pos.Raw.next src i
      let w := (Substring.Raw.mk src s i).toString
      keys := keys.insert w
      -- without trailing `!` / `?` (one byte each)
      let mut e := i.byteIdx
      while e > s.byteIdx && (String.Pos.Raw.get src ⟨e - 1⟩ == '!' || String.Pos.Raw.get src ⟨e - 1⟩ == '?') do e := e - 1
      if e < i.byteIdx && e > s.byteIdx then keys := keys.insert (Substring.Raw.mk src s ⟨e⟩).toString
    else
      i := String.Pos.Raw.next src i
  return keys

/-- the starting numbers Lean will pick quotation contexts from in the planned window, in order (see `quotHints`) -/
initialize planHints : IO.Ref (Array Nat) ← IO.mkRef #[]

/-- Where Lean starts looking for a free quotation-context number for this command (`withInitQuotContext`): a hash
of the command's text (`elabCommandTopLevel`), then for a declaration a hash of its name (`elabMutualDef`,
`elabDeclaration`). Lean takes the first number from there that the module has not used yet. A declaration whose
name is only made while it is elaborated (`instance` without a name) gives no second hint: the driver
then may miss a clash, which the commit check still catches (the window runs again). -/
def quotHints (cmd : Syntax) : Array Nat := Id.run do
  let mut out := #[]
  if let some ss := cmd.getSubstring? (withLeading := false) (withTrailing := false) then
    -- `hash ss.toString.trimAscii.copy`, taken in place (a command can be hundreds of megabytes)
    let src := ss.str
    let mut b := ss.startPos
    let mut e := ss.stopPos
    while b < e && (String.Pos.Raw.get src b).isWhitespace do b := String.Pos.Raw.next src b
    while b < e && (String.Pos.Raw.get src (String.Pos.Raw.prev src e)).isWhitespace do e := String.Pos.Raw.prev src e
    out := out.push (rangeHash src b.byteIdx e.byteIdx).toUInt32.toNat
  if cmd.isOfKind ``Lean.Parser.Command.declaration then
    let decl := cmd[1]
    let k := decl.getKind
    if k == ``Lean.Parser.Command.abbrev || k == ``Lean.Parser.Command.definition ||
        k == ``Lean.Parser.Command.theorem || k == ``Lean.Parser.Command.opaque then
      out := out.push (hash #[decl[1][0].getId]).toUInt32.toNat
    else if k == ``Lean.Parser.Command.example then
      out := out.push (hash #[`_example]).toUInt32.toNat
    else if k == ``Lean.Parser.Command.instance && !decl[3].isNone then
      out := out.push (hash #[decl[3][0][0].getId]).toUInt32.toNat
    else if k == ``Lean.Parser.Command.axiom || k == ``Lean.Parser.Command.inductive ||
        k == ``Lean.Parser.Command.classInductive || k == ``Lean.Parser.Command.structure then
      out := out.push (hash (Lean.Elab.expandDeclIdCore decl[1]).1).toUInt32.toNat
  return out

/-- Reads the commands ahead without elaborating them, except the scope commands: up to `maxCmds`, or through the
first command that is not neutral, or to the end. With `limit` (the text is a cut of the file that stops at that
byte): a command that reaches the cut, or does not parse, may be incomplete, so the window ends before it.
(commands read, whether a pruned load may run them) -/
partial def planLoop (maxCmds count : Nat) (limit : Option Nat) : Frontend.FrontendM (Nat × Bool) := do
  Frontend.updateCmdPos
  let cmdState ← Frontend.getCommandState
  let ictx ← Frontend.getInputContext
  let ps ← Frontend.getParserState
  let scope := cmdState.scopes.head!
  let pmctx : Parser.ParserModuleContext :=
    { env := cmdState.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let (cmd, ps', msgs) := Parser.parseCommand ictx pmctx ps cmdState.messages
  if let some l := limit then
    if ps'.pos.byteIdx ≥ l || msgs.hasErrors || Parser.isTerminalCommand cmd then
      return (count, true)
  Frontend.setParserState ps'
  Frontend.setMessages msgs
  if msgs.hasErrors then return (count + 1, false)
  if Parser.isTerminalCommand cmd then return (count + 1, true)
  planHints.modify (· ++ quotHints cmd)
  if isNeutral.isScopeCmd cmd then
    Frontend.elabCommandAtFrontend cmd
    if (← Frontend.getCommandState).messages.hasErrors then return (count + 1, false)
  if !isNeutral cmd || count + 1 ≥ maxCmds then return (count + 1, true)
  planLoop maxCmds (count + 1) limit

/-- Extensions whose entries in a part are about that part's own declarations only, and matter only where those
declarations are loaded (ranges, docs, compiled code, equation and matcher data, reducibility and `protected` set on
the declaration itself, per-file bookkeeping). Anything else makes the part global. -/
def plainExts : Std.HashSet String := Std.HashSet.ofList [
  "symbolFrequency", "sineQueNon", "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt", "Lean.deprecatedModuleExt",
  "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt", "Lean.declRangeExt",
  "_private.Lean.ExtraModUses.0.Lean.extraModUses", "Lean.backwardDefeqAttr", "Lean.defeqAttr", "reducibilityCore",
  "Lean.IR.declMapExt", "Lean.Compiler.inlineAttrs", "recExt", "Lean.noncomputableExt", "Lean.docStringExt",
  "Lean.Meta.Match.Extension.extension", "Lean.Elab.Structural.eqnInfoExt", "Lean.Elab.WF.eqnInfoExt",
  "Lean.Meta.completionBlackListExt", "Lean.protectedExt"]

def namespacesExtName : String := "_private.Lean.Namespace.0.Lean.namespacesExt"

/-- Whether a part must be loaded by every later process (see "Pruned imports"). `start` is the environment the
process began with: a namespace it already knew was registered by an earlier part, and the first part to register
any namespace is global, so every process knows every namespace. -/
unsafe def partIsGlobal (entries : Array (Name × Array EnvExtensionEntry)) (start : Environment) : IO Bool := do
  if (← nonNeutral.get) then return true
  return entries.any fun (ext, es) =>
    let e := toString ext
    if es.isEmpty then false
    else if e == namespacesExtName then es.any fun x => !start.isNamespace (unsafeCast x : Name)
    else !(plainExts.contains e || "Lean.Compiler.LCNF.".isPrefixOf e || "_private.Lean.Compiler.LCNF.".isPrefixOf e)

def isPartOf (main m : Name) : Bool := (Name.str main "_frugal").isPrefixOf m

/-- The import list a part is written with under pruning: the file's own imports, and the parts that define a
constant mentioned in the type of any constant of this part or in the value of any definition of it. -/
def partImports (env : Environment) (main : Name) (base? : Option (Array Import) := none) : Array Import := Id.run do
  let kenv := env.toKernelEnv
  let used : NameSet := kenv.constants.foldStage2 (fun (s : NameSet) _ (c : ConstantInfo) =>
    let s := c.type.getUsedConstants.foldl (fun s n => s.insert n) s
    match c with
    | .defnInfo v => v.value.getUsedConstants.foldl (fun s n => s.insert n) s
    | _ => s) {}
  let mut mods : NameSet := {}
  for n in used do
    if let some i := env.getModuleIdxFor? n then
      if let some m := env.header.moduleNames[i.toNat]? then
        -- (the slice is not a part: what it copies is in the file's real imports, never in its own files)
        if isPartOf main m && m != .str (.str main "_frugal") "slice" then mods := mods.insert m
  -- under slicing a part is written against the file's slice base, whatever this process loaded (a full load
  -- after an error must not make the part pull every earlier module of the project into later processes)
  let orig := base?.getD (env.header.imports.filter fun i => !isPartOf main i.module)
  return orig ++ (mods.toList.toArray.qsort (·.toString < ·.toString)).map fun m => ({ module := m } : Import)

/-- the last string component of a name without macro scopes: what an identifier ending in it is looked up by -/
def lastKey : Name → Option String
  | .str _ s => some s
  | .num p _ => lastKey p
  | .anonymous => none

/-- the words this part's constants are found by, and how many constants it has -/
def partKeys (env : Environment) : Std.HashSet String × Nat :=
  env.toKernelEnv.constants.foldStage2 (fun (acc : Std.HashSet String × Nat) (name : Name) _ =>
    ((match lastKey name.eraseMacroScopes with | some k => acc.1.insert k | none => acc.1), acc.2 + 1)) ({}, 0)

/-- Lean's quotation contexts for a file `M` are `M.<n>._hygCtx`, one or two per command, each `n` picked from a
hash and kept apart from every earlier one by `Command.State.usedQuotCtxts`. Under pruning a process starts with
none of the earlier ones but those the driver says (`.quot`), lists the ones it took (`.quot.new`), and the driver
has the window run again if one of them was taken before (see "Pruned imports"). -/
def quotName (main : Name) (n : Nat) : Name := .str (.num main n) "_hygCtx"

def quotNum (main : Name) : Name → Option Nat
  | .str (.num m n) "_hygCtx" => if m == main then some n else none
  | _ => none

def readNums (f : System.FilePath) : IO (Array Nat) := do
  if !(← f.pathExists) then return #[]
  return ((← IO.FS.readFile f).splitOn "\n").toArray.filterMap (·.trimAscii.toString.toNat?)

def sortDedup (a : Array Nat) : Array Nat :=
  (a.qsort (· < ·)).foldl (fun acc x => if acc.back? == some x then acc else acc.push x) #[]


/- ## Sliced imports

FRUGAL_PRUNE=1 with a project index (the driver's FRUGAL_PROJECT_DB). Importing a module loads every module below
it, so in a project where each file imports the one before, file `n` loads `n` files: time and memory per file grow
with the project (measured 12-04: +0.07 ms per earlier file; a chain of 100,000 files needs ~110 h). So a file is not
compiled against its imports but against:

1. its **slice base** (`<state>.slicebase`, from the driver): every module outside the project, and every project
   module below it that carries shared state (instances, attributes, notations, new namespaces, any command other
   than a declaration: the same rule as for parts, `partIsGlobal`), in the order a full import would load them.
   A module's base is its imports' bases, plus those imports that are global themselves;
2. a **slice** (`M._frugal.slice`, written by this process from `<state>.slice`): copies of exactly the project
   constants its window names (every constant whose last name component is a word of the window, below it in the
   project; with each one the constants named `<it>.*` of its module, and every project constant its type, or its
   value if it is a definition, mentions, transitively). Copied as they are in their own compiled modules; those
   the base already loads are left out (Lean refuses a definition imported twice).

As with pruned parts, an error under a slice is never reported: the window is compiled again with the real imports
(`.load` = `all`), and so is a window that uses a tactic which searches the whole environment. The compiled module
is written with its real imports, so whoever imports it gets everything as usual; parts are written against the
slice base. Names in the files exchanged with the driver are written component by component (`encName`). -/

def encName (n : Name) : String :=
  "\x1f".intercalate (n.components.map fun c => match c with
    | .str _ s => "s" ++ s
    | .num _ k => "n" ++ toString k
    | .anonymous => "")

def decName (t : String) : Name :=
  (t.splitOn "\x1f").foldl (fun n c =>
    if c.startsWith "n" then .num n ((c.drop 1).toString.toNat?.getD 0)
    else if c.startsWith "s" then .str n (c.drop 1).toString else n) .anonymous

/-- For files after this one (sliced imports): whether the part carries shared state other than namespaces, and
the namespaces it registers. A later file gets the namespaces of every part below it through its slice (see
`writeSlice`), so a part that only opens namespaces need not be loaded whole by every later file. -/
unsafe def partShared (entries : Array (Name × Array EnvExtensionEntry)) : IO (Bool × Array Name) := do
  let mut ns : Array Name := #[]
  let mut other := (← nonNeutral.get)
  for (ext, es) in entries do
    let e := toString ext
    if es.isEmpty then continue
    if e == namespacesExtName then ns := ns ++ es.map fun x => (unsafeCast x : Name)
    else if !(plainExts.contains e || "Lean.Compiler.LCNF.".isPrefixOf e || "_private.Lean.Compiler.LCNF.".isPrefixOf e) then
      other := true
  return (other, ns)

/-- Writes `<state>.shared.<k>` for the index: "1" or "0" (shared state besides namespaces), then one encoded
namespace a line. -/
unsafe def writeShared (stateFile : System.FilePath) (k : Nat) (entries : Array (Name × Array EnvExtensionEntry)) : IO Unit := do
  let (other, ns) ← partShared entries
  IO.FS.writeFile (stateFile.addExtension s!"shared.{k}")
    ((if other then "1" else "0") ++ "\n" ++ "".intercalate (ns.toList.map fun n => encName n ++ "\n"))

/-- The parts of the same file that a part imports, one number a line (for the project index). -/
def samePartLines (main : Name) (is : Array Import) : String :=
  "".intercalate (is.toList.filterMap fun i => match i.module with
    | .str p s => if p == .str main "_frugal" && s.startsWith "p" then some ((s.drop 1).toString ++ "\n") else none
    | _ => none)

def encImport (i : Import) : String :=
  encName i.module ++ "\t" ++ (if i.importAll then "a" else "") ++ (if i.isExported then "e" else "") ++ (if i.isMeta then "m" else "")

def decImport (l : String) : Import :=
  match l.splitOn "\t" with
  | [m, f] => { module := decName m, importAll := f.contains 'a', isExported := f.contains 'e', isMeta := f.contains 'm' }
  | _ => { module := decName l }

def readLines (f : System.FilePath) : IO (Array String) := do
  return ((← IO.FS.readFile f).splitOn "\n").toArray.filter (!·.isEmpty)

def sliceName (main : Name) : Name := .str (.str main "_frugal") "slice"

/-- Writes the slice module: copies of the constants `spec` names (module, constant), less those `base` already
loads. Returns how many it holds. -/
unsafe def writeSlice (base : Array Import) (opts : Options) (spec : Array (Name × Name)) (fname : System.FilePath)
    (mod : Name) (exact : Bool := false) (nsFrom : Array Name := #[]) : IO Nat := do
  -- `exact`: the driver left out everything the base loads (it walked the base's imports in the index), so no
  -- import is needed to find out; if it was wrong, the real import refuses the duplicate and the window runs
  -- again with the real imports
  let present ← if exact || spec.isEmpty then pure (spec.map fun _ => false) else do
    let p ← withImportModules base opts fun env0 => pure (spec.map fun (_, c) => env0.contains c)
    -- importing without extensions turns the initializers off again; the real import needs them
    enableInitializersExecution
    pure p
  let mut byMod : Std.HashMap Name NameSet := {}
  for h : i in [0:spec.size] do
    unless present[i]! do
      let (m, c) := spec[i]
      byMod := byMod.insert m ((byMod.getD m {}).insert c)
  let mut names : Array Name := #[]
  let mut consts : Array ConstantInfo := #[]
  let mut regions : Array CompactedRegion := #[]
  for (m, want) in byMod.toList do
    let (d, r) ← readModuleData (← findOLean m)
    regions := regions.push r
    for n in d.constNames, ci in d.constants do
      if want.contains n then
        names := names.push n
        consts := consts.push ci
  -- the namespaces registered by the files below that are not loaded (one part each that registers them), as a
  -- full import would know them: a part that only opens namespaces is not loaded whole by later files
  let mut nsExt : Option Name := none
  let mut nsEntries : Array EnvExtensionEntry := #[]
  for m in nsFrom do
    let (d, r) ← readModuleData (← findOLean m)
    regions := regions.push r
    for (ext, es) in d.entries do
      if toString ext == namespacesExtName then
        nsExt := some ext
        nsEntries := nsEntries ++ es
  if let some dir := fname.parent then IO.FS.createDirAll dir
  IO.eprintln s!"frugal: slice: {spec.size} asked, {present.toList.filter id |>.length} loaded already, {names.size} copied, {nsEntries.size} namespaces"
  let entries := match nsExt with | some e => #[(e, nsEntries)] | none => #[]
  let data : ModuleData := { isModule := false, imports := #[], constNames := names, constants := consts, extraConstNames := #[], entries }
  saveModuleDataParts mod #[(fname, data)]
  -- (the source modules stay mapped: freeing them crashed)
  let _ := regions
  return names.size + nsEntries.size

def toolchainRoots : List String := ["Init", "Std", "Lean", "Lake"]

/-- One line per constant this module (or part) adds: its name, the word it is found by, and the constants outside
the toolchain that its type (and its value, if it is a definition) mention. -/
def constLines (env : Environment) : Array String :=
  let kenv := env.toKernelEnv
  kenv.constants.foldStage2 (fun (acc : Array String) (name : Name) (c : ConstantInfo) =>
    let used := c.type.getUsedConstants ++ (match c with | .defnInfo v => v.value.getUsedConstants | _ => #[])
    let refs := used.foldl (fun (s : NameSet) n =>
      if n == name then s else match env.getModuleIdxFor? n with
        | some i => match env.header.moduleNames[i.toNat]? with
          | some m => if toolchainRoots.contains (m.getRoot.toString) then s else s.insert n
          | none => s
        | none => s.insert n) {}
    let word := (lastKey name.eraseMacroScopes).getD ""
    acc.push ("\t".intercalate ([encName name, word] ++ refs.toList.map encName))) #[]


structure Args where
  file    : Option String := none
  olean   : Option System.FilePath := none
  ilean   : Option System.FilePath := none
  cFile   : Option System.FilePath := none
  setup   : Option System.FilePath := none
  module  : Option Name := none
  defs    : Array String := #[]

partial def parseArgs : List String → Args → Args
  | [], a => a
  | "-o" :: x :: r, a => parseArgs r { a with olean := some x }
  | "-i" :: x :: r, a => parseArgs r { a with ilean := some x }
  | "-c" :: x :: r, a => parseArgs r { a with cFile := some x }
  | "--setup" :: x :: r, a => parseArgs r { a with setup := some x }
  | "--module" :: x :: r, a => parseArgs r { a with module := some x.toName }
  | "-D" :: x :: r, a => parseArgs r { a with defs := a.defs.push x }
  | x :: r, a =>
    if x.startsWith "-D" then parseArgs r { a with defs := a.defs.push (x.drop 2).toString }
    else if x.startsWith "--setup=" then parseArgs r { a with setup := some (System.FilePath.mk (x.drop 8).toString) }
    else if ["-R", "-j", "-t", "-T", "-M", "-s", "-b", "--plugin", "--load-dynlib", "--threads", "--tstack", "--memory", "--timeout", "--trust", "--root"].contains x then
      parseArgs (r.drop 1) a   -- options of `lean` that take a value: skip the value too
    else if x.startsWith "-" then parseArgs r a   -- --json, --root=..., and whatever else `lean` takes: not needed here
    else parseArgs r { a with file := some x }

/-- `-D name=value`, typed like the option's declaration when it is known. -/
def setOpt (opts : Options) (arg : String) : IO Options := do
  match arg.splitOn "=" with
  | [n, v] =>
    let name := n.toName
    let asBool := v == "true" || v == "false"
    match (← getOptionDecls).find? name with
    | some decl =>
      match decl.defValue with
      | .ofBool _ => return opts.set name (v == "true")
      | .ofNat _ => return opts.set name v.toNat!
      | _ => return opts.set name v
    | none =>
      if asBool then return opts.set name (v == "true")
      else match v.toNat? with
        | some k => return opts.set name k
        | none => return opts.set name v
  | _ => throw <| IO.userError s!"frugal: -D needs name=value, got {arg}"

def envNat (name : String) (dflt : Nat) : IO Nat := do
  match (← IO.getEnv name) with
  | some v => return v.toNat?.getD dflt
  | none => return dflt

unsafe def main (argv : List String) : IO UInt32 := do
  let argv ← if argv.isEmpty then
      match ← IO.getEnv "FRUGAL_ARGS_JSON" with
      | some j => match Lean.Json.parse j >>= Lean.fromJson? (α := List String) with
        | .ok xs => pure xs
        | .error e => throw <| IO.userError s!"frugal: bad FRUGAL_ARGS_JSON: {e}"
      | none => pure []
    else pure argv
  let args := parseArgs argv {}
  let some file := args.file | do IO.eprintln "frugal: no source file"; return 2
  let setup? ← args.setup.mapM ModuleSetup.load
  let mainModule : Name := (setup?.map (·.name)).getD (args.module.getD `Main)
  let stateFile : System.FilePath ← do
    match (← IO.getEnv "FRUGAL_STATE") with
    | some s => pure (System.FilePath.mk s)
    | none => pure ((args.olean.getD (System.FilePath.mk (file ++ ".olean"))).addExtension "state")
  let maxMB ← envNat "FRUGAL_MAX_MB" 3000
  let budget ← envNat "FRUGAL_MAX_COMMANDS" (10 ^ 15)
  let maxPieces ← envNat "FRUGAL_MAX_PIECES" (10 ^ 15)
  let steps ← envNat "FRUGAL_CUT_STEPS" 2000
  cutSteps.set steps
  cutMinRest.set (← envNat "FRUGAL_CUT_MIN_REST" (max 1 (steps / 4)))
  cutLog.set ((← IO.getEnv "FRUGAL_CUT_LOG") == some "1")
  let cfg : Cfg := { budget, maxMB, maxPieces, kernel := (← IO.getEnv "FRUGAL_CUT_KERNEL") != some "0" }
  -- What this process reads of the source. Under pruning with the driver: only its window, which the driver cuts
  -- out of a copy of the file with line endings made `\n` (`.win`, starting at byte `winStart` of that copy;
  -- `.winstart` says where, and whether the window runs to the end of the file), and the file's first bytes for
  -- its header (`.head`). Otherwise the whole file. The driver names the text by FRUGAL_SOURCE_ID.
  let sourceIdEnv ← IO.getEnv "FRUGAL_SOURCE_ID"
  let pruneAsked := (← IO.getEnv "FRUGAL_ROLL") == some "1" && args.olean.isSome &&
    (← IO.getEnv "FRUGAL_PRUNE") == some "1" && !(← (stateFile.addExtension "n").pathExists)
  let loadText ← if pruneAsked && (← (stateFile.addExtension "load").pathExists) then
      pure (← IO.FS.readFile (stateFile.addExtension "load")).trimAscii.toString
    else pure ""
  let windowed := pruneAsked && sourceIdEnv.isSome && loadText != "whole" && (← (stateFile.addExtension "head").pathExists)
  let winStartFile := stateFile.addExtension "winstart"
  let (hasWin, winStart, winEof) ← if windowed && (← winStartFile.pathExists) then do
      let ws := ((← IO.FS.readFile winStartFile).trimAscii.toString.splitOn " ").toArray
      pure (true, (ws[0]?.bind (·.toNat?)).getD 0, ws[2]? == some "1")
    else pure (false, 0, true)
  checkRangeHash
  -- after a split (see "A command split across processes") the text is the overlay, with its original's id
  let overlay := stateFile.addExtension "text"
  let overlayId := stateFile.addExtension "textid"
  let useOverlay := !windowed && (← overlay.pathExists) && (← overlayId.pathExists)
  let input ← if windowed then
      (if hasWin then readText (stateFile.addExtension "win") else pure "")
    else if useOverlay then readText overlay
    else readText file
  let headText ← if windowed then IO.FS.readFile (stateFile.addExtension "head") else pure ""
  let sourceId : UInt64 ← if useOverlay then
      pure ((← IO.FS.readFile overlayId).trimAscii.toString.toNat!.toUInt64)
    else pure <| match sourceIdEnv with
      | some t => hash t
      | none => hash input
  enableInitializersExecution
  cutDefs.set ((← IO.getEnv "FRUGAL_CUT_DEFS") == some "1")
  dropSnapshots.set ((← IO.getEnv "FRUGAL_KEEP_SNAPSHOTS") != some "1")
  let termMin ← envNat "FRUGAL_TERM_BYTES" 0
  termBytes.set termMin
  termLog.set ((← IO.getEnv "FRUGAL_TERM_LOG") == some "1")
  stmtBytes.set (← envNat "FRUGAL_STMT_BYTES" 0)
  stmtShare.set ((← IO.getEnv "FRUGAL_STMT_SHARE") != some "0")
  if (← IO.getEnv "FRUGAL_PLAIN_SEQ") != some "0" then
    installPlainSequences
    if steps > 0 && termMin == 0 then installDeclarationNote
  let lazyMin ← envNat "FRUGAL_LAZY_BYTES" 0
  lazyBytes.set lazyMin
  if termMin > 0 || lazyMin > 0 then
    installDeclarationNote
    installTermScope
  if lazyMin > 0 then installLazy input lazyMin
  initSearchPath (← findSysroot)
  -- rolling parts: the parts are written beside the file's own compiled module and found from there
  let rolling := (← IO.getEnv "FRUGAL_ROLL") == some "1" && args.olean.isSome
  rollOn.set rolling
  let root := moduleRoot (args.olean.getD ".") mainModule
  if rolling then searchPathRef.modify (root :: ·)
  let inputCtx := Parser.mkInputContext input file
  let hdrCtx := if windowed then Parser.mkInputContext headText file else inputCtx
  -- a byte of this process's text, as a byte of the file
  let absOf (rel : Nat) : Nat := if windowed then rel + winStart else rel
  let countFile := stateFile.addExtension "n"
  let mut links : Nat := 0
  if (← countFile.pathExists) then
    links := (← IO.FS.readFile countFile).trimAscii.toString.toNat!
  -- the links are only needed while the file is being compiled; they go when it ends, well or badly
  let dropState : IO Unit := do
    for g in [1:links+2] do
      try IO.FS.removeFile (link stateFile g) catch _ => pure ()
    for ext in ["n", "deps", "cursor", "cursor.base", "load", "want", "window", "wsize", "globals", "pos", "text", "textid"] do
      try IO.FS.removeFile (stateFile.addExtension ext) catch _ => pure ()
  let cursorThere ← (cursorFile stateFile).pathExists
  -- pruned imports (see "Pruned imports"): not while a snapshot is being carried
  let prune := pruneAsked && rolling && links == 0
  -- splitting a command: rolling parts, the whole text in this process (no window, no pruning), no snapshot
  splitOn.set ((← IO.getEnv "FRUGAL_SPLIT") == some "1" && rolling && !pruneAsked && !windowed && links == 0)
  splitEvery.set (← envNat "FRUGAL_SPLIT_PIECES" 0)
  splitMB.set maxMB
  writeFactor.set (← envNat "FRUGAL_WRITE_FACTOR" 5)
  let loadFile := stateFile.addExtension "load"
  let wantFile := stateFile.addExtension "want"
  let windowFile := stateFile.addExtension "window"
  let globalsFile := stateFile.addExtension "globals"
  let clearPlan : IO Unit := do
    for f in [loadFile, wantFile, windowFile, stateFile.addExtension "wsize"] do
      try IO.FS.removeFile f catch _ => pure ()
  let globals : Array Nat ← if prune && (← globalsFile.pathExists) then
      pure <| ((← IO.FS.readFile globalsFile).splitOn "\n").toArray.filterMap (·.trimAscii.toString.toNat?)
    else pure #[]
  -- what this process loads of the earlier parts: no `.load` = plan the next window; `all`; or a list
  let load? : Option (Option (Array Nat)) ← if prune && (← loadFile.pathExists) then do
      let t := (← IO.FS.readFile loadFile).trimAscii.toString
      if t == "all" || t == "whole" then pure (some none)
      else pure (some (some ((t.splitOn " ").toArray.filterMap (·.trimAscii.toString.toNat?))))
    else pure none
  let planning := prune && load?.isNone
  -- sliced imports (see "Sliced imports"): the driver's slice base, unless this window runs with everything loaded
  let sliceBaseFile := stateFile.addExtension "slicebase"
  let sliceFile := stateFile.addExtension "slice"
  let partBase? : Option (Array Import) ← if prune && (← sliceBaseFile.pathExists) then do
      let ls ← readLines sliceBaseFile
      pure (if ls == #["-"] then none else some (ls.map decImport))
    else pure none
  let sliceBase? := if loadText == "all" || loadText == "whole" then none else partBase?
  let sliceMod := sliceName mainModule
  let mut sliced : Nat := 0
  -- the imports this file really has: what its compiled module is written with
  let realImports ← IO.mkRef (#[] : Array Import)
  -- the header's imports and the options from the command line and the setup, as a fresh start makes them
  let headerEnv (extra : Array Import) : IO (Option (Environment × Options × Parser.ModuleParserState × Nat)) := do
    let mut opts : Options := {}
    for d in args.defs do
      opts ← setOpt opts d
    let (header, parserState, messages) ← Parser.parseHeader hdrCtx
    let hdr : HeaderSyntax := header
    let real := (setup?.bind (·.imports?)).getD (HeaderSyntax.imports hdr)
    realImports.set real
    if let some setup := setup? then
      setup.dynlibs.forM Lean.loadDynlib
      opts := opts.mergeBy (fun _ _ hOpt => hOpt) setup.options.toOptions
    -- under a slice: the slice base, then the slice of this window (a run only: `load?` given), then the parts
    let mut nSlice := 0
    let base ← match sliceBase? with
      | some b => do
        -- a run gets its slice; a plan (no `load`) gets one that carries only the namespaces of the files below
        if (← sliceFile.pathExists) then
          let lines ← readLines sliceFile
          let spec := lines.filterMap fun l => match l.splitOn "\t" with
            | [m, c] => if m == "#ns" then none else some (decName m, decName c)
            | _ => none
          let nsFrom := lines.filterMap fun l => match l.splitOn "\t" with
            | ["#ns", m] => some (decName m)
            | _ => none
          if !spec.isEmpty || !nsFrom.isEmpty then
            nSlice ← writeSlice (b ++ extra) opts spec (modToFilePath root sliceMod "olean") sliceMod
              (exact := lines.contains "#exact") (nsFrom := nsFrom)
        pure (if nSlice > 0 then b.push { module := sliceMod } else b)
      | none => pure real
    let (env, messages) ← match setup? with
      | some setup => do
        Elab.processHeaderCore (leakEnv := true) (HeaderSyntax.startPos hdr) (base ++ extra)
          (strictOr setup.isModule (HeaderSyntax.isModule hdr)) opts messages hdrCtx 0 setup.plugins setup.name setup.package? setup.importArts
      | none =>
        if extra.isEmpty && sliceBase?.isNone then do
          -- Pass `leakEnv := true` (matching lines above and Lean's own `--incr-save`) so
          -- `ImportedConsts` does not attach a non-compactable external `LookupCache` (v4.37+).
          let (env, messages) ← processHeader header opts messages hdrCtx (leakEnv := true) (mainModule := mainModule)
          pure (env, messages)
        else
          Elab.processHeaderCore (leakEnv := true) (HeaderSyntax.startPos hdr) (base ++ extra)
            (HeaderSyntax.isModule hdr) opts messages hdrCtx (mainModule := mainModule)
    for msg in messages.toList do
      IO.eprint (← msg.toString)
    if messages.hasErrors then return none
    return some (env, opts, parserState, nSlice)
  -- the imports could not be loaded. Under anything narrower than the real imports and every part (a slice, its
  -- base, some parts) that is never the file's fault: the window runs again with the real imports and every part
  -- (or, with no plan yet, the file goes on as plain rolling). Only a failure with everything loaded is reported.
  let importFailed : IO UInt32 := do
    if prune && loadText != "all" && loadText != "whole" then
      IO.FS.writeFile loadFile (if load?.isSome then "all" else "whole")
      IO.eprintln "frugal: the imports of a narrowed load did not load; running again with the real imports"
      return 75
    return 1
  let mut parts : Nat := 0
  let (start, earlier, readBack) : Saved × Array CompactedRegion × Nat ←
    if links > 0 then
      try load stateFile links
      catch ex => do
        -- not even the first link reads: start again from nothing rather than fail
        IO.eprintln s!"frugal: {ex}; the saved state is dropped, starting again"
        dropState
        return 75
    else if rolling && cursorThere then do
      -- carry on a file written as parts: load the file's imports and every part so far, then the cursor
      let n := (← IO.FS.readFile (stateFile.addExtension "parts")).trimAscii.toString.toNat!
      let everyPart := (Array.range n).map (· + 1)
      let chosen := if !prune then everyPart else match load? with
        | some (some l) => sortDedup (globals ++ l.filter (· ≤ n))
        | some none => everyPart
        | none => sortDedup globals
      let extra := chosen.map fun i => ({ module := partName mainModule i } : Import)
      let some (env, opts, _, ns) ← (try headerEnv extra catch ex => do IO.eprintln s!"frugal: {ex}"; pure none)
        | return (← importFailed)
      sliced := ns
      let c ← try loadCursor stateFile
        catch ex => do
          -- a cursor that cannot be read costs the parts too: start again from nothing rather than fail
          IO.eprintln s!"frugal: {ex}; the cursor and parts are dropped, starting again"
          dropState
          try IO.FS.removeFile (stateFile.addExtension "parts") catch _ => pure ()
          return 75
      if c.source != sourceId then
        IO.eprintln "frugal: the parts belong to another text of this file; dropped, starting again"
        dropState
        try IO.FS.removeFile (stateFile.addExtension "parts") catch _ => pure ()
        return 75
      if windowed && !(hasWin && c.parserState.pos.byteIdx == winStart) then
        -- the driver has not cut this process's window yet (or cut it elsewhere): say where it starts
        IO.FS.writeFile (stateFile.addExtension "pos") s!"{c.parserState.pos.byteIdx} {c.line} {c.col}"
        return 75
      if windowed then posBase.set (c.line, c.col)
      parts := c.parts
      let scopes := shiftScopes (fun a => if a ≥ winStart || !windowed then some (if windowed then a - winStart else a) else none) c.scopes
      let env ← replayScopes env scopes
      let given ← readNums (stateFile.addExtension "quot")
      let quot := if prune then given.foldl (fun s n => s.insert (quotName mainModule n)) {}
        else c.usedQuotCtxts
      let cmdState := { Command.mkState env {} opts with
        scopes, usedQuotCtxts := quot, nextMacroScope := c.nextMacroScope,
        maxRecDepth := c.maxRecDepth, ngen := c.ngen, auxDeclNGen := c.auxDeclNGen, infoState := { enabled := false } }
      IO.eprintln s!"frugal: carried on from part {c.parts}, {c.done} commands done before"
      let parserState := if windowed then { c.parserState with pos := ⟨0⟩ } else c.parserState
      pure ({ cmdState, parserState, done := c.done, errors := c.errors, initModIdxs := getRegularInitAttrModIdxs env,
              source := c.source, nextCut := c.nextCut, redone := c.redone, finished := c.finished, localDepth := c.localDepth }, #[], 0)
    else do
      if windowed then
        -- the first window starts where the header ends; the driver is told that and the file's imports (for its
        -- slice base) before anything is imported
        let (header, ps0, _) ← Parser.parseHeader hdrCtx
        let hdr : HeaderSyntax := header
        let e := ps0.pos.byteIdx
        unless hasWin && winStart == e do
          let real := (setup?.bind (·.imports?)).getD (HeaderSyntax.imports hdr)
          IO.FS.writeFile (stateFile.addExtension "imports")
            ("\n".intercalate (#["#self\t" ++ encName mainModule] ++ (if HeaderSyntax.isModule hdr then #["#module"] else #[]) ++
              real.map encImport).toList ++ "\n")
          let hp := hdrCtx.fileMap.toPosition ps0.pos
          IO.FS.writeFile (stateFile.addExtension "pos") s!"{e} {hp.line} {hp.column}"
          return 75
      let some (env, opts, parserState, ns) ← (try headerEnv #[] catch ex => do IO.eprintln s!"frugal: {ex}"; pure none)
        | return (← importFailed)
      sliced := ns
      let mut parserState := parserState
      if windowed then
        let e := parserState.pos.byteIdx
        let hp := hdrCtx.fileMap.toPosition parserState.pos
        posBase.set (hp.line, hp.column)
        parserState := { parserState with pos := ⟨0⟩ }
      let given ← readNums (stateFile.addExtension "quot")
      let quot := if prune then given.foldl (fun s n => s.insert (quotName mainModule n)) {}
        else {}
      let cmdState := { Command.mkState env {} opts with infoState := { enabled := false }, usedQuotCtxts := quot }
      pure ({ cmdState, parserState, done := 0, initModIdxs := getRegularInitAttrModIdxs env, source := sourceId }, #[], 0)
  links := readBack
  if prune then
    -- for the driver's log: how many modules this process loaded, and how many constants came in a slice
    IO.FS.writeFile (stateFile.addExtension "loaded") s!"{start.cmdState.env.header.moduleNames.size} {sliced}"
  if links > 0 && start.source != sourceId then
    -- left behind by a run on another version of this file: start again from nothing
    IO.eprintln "frugal: the saved state belongs to another text of this file; dropped, starting again"
    dropState
    return 75
  if planning then
    let maxCmds ← do
      let wf := stateFile.addExtension "wsize"
      if (← wf.pathExists) then pure ((← IO.FS.readFile wf).trimAscii.toString.toNat?.getD 1)
      else envNat "FRUGAL_WINDOW" 20000
    let a := start.parserState.pos.byteIdx
    let limit := if windowed && !winEof then some input.utf8ByteSize else none
    let ((cnt, ok), st) ← (planLoop (max 1 maxCmds) 0 limit).run { inputCtx }
      |>.run { commandState := start.cmdState, parserState := start.parserState, cmdPos := start.parserState.pos }
    if cnt == 0 then
      -- not one whole command in the text the driver cut: it cuts twice as much next time
      IO.FS.writeFile wantFile "+\n"
      IO.eprintln s!"frugal: no whole command in {input.utf8ByteSize} bytes of text; asking for more"
      return 76
    let b := st.parserState.pos.byteIdx
    let keys := textKeys input a b
    let full := !ok || keys.toList.any fun k => fullLoadWords.contains k || k.contains '\n'
    -- a window that reaches the end of the file has no end mark: its process runs to the end
    IO.FS.writeFile windowFile s!"{if b ≥ input.utf8ByteSize && (!windowed || winEof) then 0 else absOf b} {cnt}"
    IO.FS.writeFile wantFile (if full then "*\n" else String.intercalate "\n" keys.toList ++ "\n")
    IO.FS.writeFile (stateFile.addExtension "hints") ("\n".intercalate ((← planHints.get).map toString).toList ++ "\n")
    IO.eprintln s!"frugal: planned {cnt} command(s), {b - a} bytes: {if full then "every part to be loaded" else s!"{keys.size} words to look up"}"
    return 76
  let startEnv := start.cmdState.env
  let quotTaken (cs : Command.State) : Array Nat :=
    cs.usedQuotCtxts.foldl (init := #[]) fun acc n =>
      if start.cmdState.usedQuotCtxts.contains n then acc else match quotNum mainModule n with
        | some i => acc.push i
        | none => acc
  if prune then
    if let some (some _) := load? then
      pruneOn.set true
      pure ()
    if (windowed || load?.isSome && loadText != "whole") && (← windowFile.pathExists) then
      -- the window's end, in this process's text (0: none)
      let e := (((← IO.FS.readFile windowFile).splitOn " ").headD "0").trimAscii.toString.toNat?.getD 0
      windowEnd.set (if e == 0 then 0 else if windowed then e - winStart else e)
  cutNext.set start.nextCut
  let d0 : Drive := { n := start.done, errors := start.errors, finished := start.finished, values := start.values, pending := start.pending, redone := start.redone, localDepth := start.localDepth }
  baseMB.set (← residentMB)
  let ((finished, d), st) ← ((drive cfg).run d0).run { inputCtx }
    |>.run { commandState := start.cmdState, parserState := start.parserState, cmdPos := start.parserState.pos }
  let (n, errors) := (d.n, d.errors)
  let cutNote := if d.values.isEmpty && d.pending.isNone && d.redone == 0 then "" else
    s!", {d.values.size} pieces done" ++ (match d.pending with | some pd => s!", {pd.queue.size} waiting" | none => "") ++
    (if d.redone > 0 then s!", {d.redone} declaration(s) compiled again without cuts" else "")
  if ((← pruneOn.get) || windowed) && ((← pruneAbort.get) || (!finished && !(d.pending.isNone && d.localDepth.isNone))) then
    -- An error under a pruned load: the window runs again with every part loaded. No place to end a part at the
    -- window's end (a `local` in force, pieces waiting): the file goes on as plain rolling, every part loaded and
    -- the whole text read, until a part is written. Nothing of this process is kept.
    let abort ← pruneAbort.get
    -- the same window again (its end stays) with every part; or no window at all
    unless abort do clearPlan
    IO.FS.writeFile loadFile (if abort then "all" else "whole")
    IO.eprintln s!"frugal: {if abort then "an error under a pruned load; the window runs again with every part loaded" else "no place to end a part at the window's end; going on with every part loaded and the whole text"}"
    return 75
  if !finished && rolling && links == 0 && d.pending.isNone && d.localDepth.isNone then
    -- write what this process made as the next part, then a cursor to carry on from
    let k := parts + 1
    let env := st.commandState.env
    let pname := partName mainModule k
    let ppath := modToFilePath root pname "olean"
    if let some dir := ppath.parent then IO.FS.createDirAll dir
    let penv := retargetIRModule (env.setMainModule pname) env.mainModule pname
    let pimports := if prune then some (partImports penv mainModule partBase?) else none
    let entries ← measuredWrite stateFile (← baseMB.get) ppath (writeModuleWith penv ppath d.values pimports) (← splitSeen.get)
    let mut kind := ""
    if prune then
      let global ← partIsGlobal entries startEnv
      let (keys, consts) := partKeys penv
      let mb := (← ppath.metadata).byteSize.toFloat / 1048576.0
      IO.FS.writeFile (stateFile.addExtension s!"keys.{k}")
        (s!"#part {k}\n#consts {consts}\n#mb {mb}\n#global {if global then 1 else 0}\n" ++ String.intercalate "\n" keys.toList ++ "\n")
      let why := if (← nonNeutral.get) then "a command other than a declaration" else
        ", ".intercalate ((entries.filter fun (ext, es) => !es.isEmpty && !(plainExts.contains (toString ext) ||
          "Lean.Compiler.LCNF.".isPrefixOf (toString ext) || "_private.Lean.Compiler.LCNF.".isPrefixOf (toString ext))).map
          (toString ·.1)).toList
      kind := if global then s!", loaded by every later process ({why})" else
        s!", loaded where named; imports {(pimports.getD #[]).size} module(s)"
      IO.FS.writeFile (stateFile.addExtension "next.global") (if global then "1" else "0")
      if partBase?.isSome then
        IO.FS.writeFile (stateFile.addExtension s!"consts.{k}") ("\n".intercalate (constLines penv).toList ++ "\n")
        IO.FS.writeFile (stateFile.addExtension s!"pimports.{k}") (samePartLines mainModule (pimports.getD #[]))
        writeShared stateFile k entries
    let cs := st.commandState
    let rel := st.parserState.pos
    let here := fixPos (← posBase.get) (inputCtx.fileMap.toPosition rel)
    -- under pruning: staged for the driver to commit (see "Commit"); the quotation contexts go to the driver
    let target := if prune then stateFile.addExtension "next" else stateFile
    if prune then IO.FS.writeFile (stateFile.addExtension "quot.new") ("\n".intercalate ((quotTaken cs).map toString).toList)
    saveCursor target k env.header.regions {
      scopes := shiftScopes (fun a => some (absOf a)) cs.scopes,
      usedQuotCtxts := if prune then {} else cs.usedQuotCtxts, nextMacroScope := cs.nextMacroScope,
      maxRecDepth := cs.maxRecDepth, ngen := cs.ngen, auxDeclNGen := cs.auxDeclNGen,
      parserState := { st.parserState with pos := ⟨absOf rel.byteIdx⟩ }, line := here.line, col := here.column,
      done := n, errors, parts := k, source := sourceId,
      nextCut := (← cutNext.get), redone := d.redone, finished := d.finished, localDepth := d.localDepth }
    IO.FS.writeFile (target.addExtension "parts") (toString k)
    if prune then IO.FS.writeFile (target.addExtension "pos") s!"{absOf rel.byteIdx} {here.line} {here.column}"
    let ranges ← splitRanges.get
    unless ranges.isEmpty do
      -- after the part and the cursor (a stop in between leaves the old text, which only costs the progress)
      unless useOverlay do
        IO.FS.writeFile overlayId (toString sourceId)
        IO.FS.withFile file .read fun h => IO.FS.withFile overlay .write fun o => do
          repeat
            let b ← h.read 8388608
            if b.isEmpty then break
            o.write b
      for (a, b, n) in ranges do
        overwriteRange overlay input a b ("_root_." ++ toString n)
    IO.eprintln s!"frugal: paused after {n} commands, part {k} written ({(← ppath.metadata).byteSize / 1048576} MB){kind}{cutNote}"
    return 75
  if !finished then
    save stateFile (links + 1) earlier { start with
      cmdState := st.commandState, parserState := st.parserState, done := n, errors,
      values := d.values, pending := d.pending, nextCut := (← cutNext.get), finished := d.finished, redone := d.redone, localDepth := d.localDepth }
    IO.eprintln s!"frugal: paused after {n} commands{cutNote}"
    return 75
  let (scopes, thms, undone) ← termStats.get
  let lazies ← lazyCount.get
  let again ← termRedone.get
  let stmts ← stmtMade.get
  let cutNote := if scopes + undone + lazies + again == 0 then cutNote else
    cutNote ++ s!", {scopes} term scopes ({thms} auxiliary theorems, {undone} abandoned)" ++
      (if lazyMin > 0 then s!", {lazies} brackets parsed lazily" else "") ++
      (if stmts > 0 then s!", {stmts} statement pieces" else "") ++
      (if again > 0 then s!", {again} command(s) with errors run again without them" else "")
  IO.eprintln s!"frugal: finished, {n} commands, {links + 1} process(es){cutNote}"
  if errors then
    dropState
    try IO.FS.removeFile (stateFile.addExtension "parts") catch _ => pure ()
    return 1
  let env := st.commandState.env
  if let some olean := args.olean then
    -- under pruning this process loaded only some parts: the module still imports every one of them
    -- (and, read in windows, its declaration ranges are moved to the file's lines: the same path writes both)
    let real ← realImports.get
    let is? := if prune then
        some (real ++ (Array.range parts).map fun i => ({ module := partName mainModule (i + 1) } : Import))
      else none
    if prune && partBase?.isSome then
      -- under sliced imports the last stretch is a part like the others, and the module itself only imports its
      -- parts: so a later file can load just the parts that carry shared state (and copies of what it names),
      -- never the whole file (a file importing one of ten million theorems would otherwise load all of them)
      let k := parts + 1
      let pname := partName mainModule k
      let ppath := modToFilePath root pname "olean"
      if let some dir := ppath.parent then IO.FS.createDirAll dir
      let penv := retargetIRModule (env.setMainModule pname) env.mainModule pname
      let pimp := partImports penv mainModule partBase?
      let entries ← measuredWrite stateFile (← baseMB.get) ppath (writeModuleWith penv ppath d.values (some pimp)) (← splitSeen.get)
      let every := (Array.range k).map fun i => ({ module := partName mainModule (i + 1) } : Import)
      saveModuleDataParts mainModule #[(olean,
        { isModule := false, imports := real ++ every, constNames := #[], constants := #[], extraConstNames := #[], entries := #[] })]
      -- for the project index: which part it is, whether it carries shared state, its constants and part imports
      IO.FS.writeFile (stateFile.addExtension "final.part") (toString k)
      IO.FS.writeFile (stateFile.addExtension "final.global") (if (← partIsGlobal entries startEnv) then "1" else "0")
      IO.FS.writeFile (stateFile.addExtension "consts.final") ("\n".intercalate (constLines penv).toList ++ "\n")
      IO.FS.writeFile (stateFile.addExtension s!"pimports.{k}") (samePartLines mainModule pimp)
      writeShared stateFile k entries
    else
      discard <| measuredWrite stateFile (← baseMB.get) olean (writeModuleWith env olean d.values is?) (← splitSeen.get)
  if let some ilean := args.ilean then
    -- the editor index: not made (nothing in the pipeline reads it), but Lake expects the file
    IO.FS.writeFile ilean "{\"version\":4,\"module\":\"\",\"directImports\":[],\"references\":{},\"decls\":{}}"
  if let some c := args.cFile then
    let data ← Compiler.LCNF.emitC mainModule |>.toIO' { fileName := file, fileMap := default } { env }
    IO.FS.writeFile c data
  if prune then
    -- the driver checks the quotation contexts of this last stretch, then removes the state (see "Commit")
    IO.FS.writeFile (stateFile.addExtension "quot.new") ("\n".intercalate ((quotTaken st.commandState).map toString).toList)
  else
    dropState
    try IO.FS.removeFile (stateFile.addExtension "parts") catch _ => pure ()
  if parts > 0 then IO.eprintln s!"frugal: the module imports its {parts} part(s), M._frugal.p000001 .. p{parts}"
  try IO.FS.removeFile (modToFilePath root sliceMod "olean") catch _ => pure ()
  return 0
