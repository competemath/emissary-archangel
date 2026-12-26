import Lean.Replay

open Lean

/-!
Kernel-replay checker for Lean >= v4.38 where `leanchecker` switched to `--from-export`.
Loads `mod` via `importModules`, separates stdlib modules (`Init`/`Std`/`Lean`/`Lake`) from
local/frugal modules, imports the stdlib base, and replays every constant from every local
module (including `_frugal` rolling parts) through `Kernel.Environment.replay`.
-/

private def isStdlibMod (n : Name) : Bool :=
  match n.getRoot with
  | .str .anonymous s => s == "Init" || s == "Std" || s == "Lean" || s == "Lake"
  | _ => false

def main (args : List String) : IO UInt32 := do
  let [modStr] := args | throw <| IO.userError "usage: ReplayCheck <ModuleName>"
  let sysroot ←
    match ← IO.getEnv "LEAN_SYSROOT" with
    | some s => pure (System.FilePath.mk s)
    | none =>
      match (← IO.appDir).parent with
      | some p => pure p
      | none => findSysroot
  initSearchPath sysroot
  let mod := modStr.toName
  let env ← importModules #[{ module := mod }] {} (loadExts := false)
  let mut stdImports : Array Import := #[]
  let mut localConsts : Std.HashMap Name ConstantInfo := {}
  for idx in [:env.header.moduleNames.size] do
    let mname := env.header.moduleNames[idx]!
    if isStdlibMod mname then
      stdImports := stdImports.push { module := mname }
    else
      let mdata := env.header.moduleData[idx]!
      for i in [:mdata.constNames.size] do
        let cname := mdata.constNames[i]!
        localConsts := localConsts.insert cname mdata.constants[i]!
  let baseEnv ←
    if stdImports.isEmpty then
      mkEmptyEnvironment
    else
      importModules stdImports {} (loadExts := false)
  let replayed ←
    try
      baseEnv.toKernelEnv.replay localConsts
    catch ex =>
      IO.eprintln s!"ReplayCheck: kernel replay rejected {mod}: {ex}"
      return 1
  for (cname, ci) in localConsts do
    if !ci.isUnsafe && !ci.isPartial && !replayed.constants.contains cname then
      IO.eprintln s!"ReplayCheck: constant {cname} missing after kernel replay of {mod}"
      return 1
  return 0
