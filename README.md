# Emissary-Archangel

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23047570.svg)](https://doi.org/10.5281/zenodo.23047570)

Translates verified Lean theorems from a source corpus on one Lean toolchain
into the [Tengoku](https://github.com/competemath/tengoku) tree on its
toolchain, and vouches for each translation twice before it is banked.

A translation of a theorem `T` is accepted only when

1. **Gate 1 — [Leak IV](https://github.com/mikael-bashir/leak-iv)**: the translated script elaborates on the Tengoku
   environment with no errors, no warnings and no `sorry`, and
2. **Gate 2 — Archangel**: the *original* `T` is replayed from an export of
   its module into that same environment and the kernel accepts
   `fun h => h : T_translated → T_original` — the translation proves at
   least what the original proved, under the original's own names.

Accepted translations are banked as **staging** records in the tree's
repository; a record becomes **trusted** only when its module builds in the
tree (`scripts/promote.py` there).

## Two ingestion lanes today (which to use)

1. **Whole-library factory & Intake Cannon (`scripts/bump/`, `.github/workflows/bump-*.yml`, `.github/workflows/cannon-poll.yml` — primary production path):** Ports and verifies an entire registered repository on GitHub runners without Claude or Leak (`TolerantBuild` → compiler-guided `repair` → `portfolio` → batched `Gate 2` with kernel `Eq.refl` definitional checks → `TengokuLeak` scoping + `roots_tree` qualification → SLSA-attested `intake` and `extend` bundle PRs to Tengoku). For heavy repositories (60k+ files or tight 16 GB runner limits), it integrates own-memory (`RssAnon + VmSwap`) watchdogs, `frugal` OOM-only rolling compile fallback (`scripts/frugal/`), flat-RAM per-module `olean-export` (`scripts/olean-export/`), and the `competemath/dead-drop` 5-channel anti-refire poller (`scripts/bump/cannon_poll.py`). See [`scripts/bump/README.md`](scripts/bump/README.md).
2. **Per-theorem agentic translation (`.github/workflows/translate*.yml`, Next.js console + Claude bridge + Leak IV — documented below):** Used when individual theorem proofs require interactive agent tactic search rather than whole-library compiler porting.

## Names

| Name | Meaning |
|---|---|
| **Emissary** | The translation side: reconstructing the original theorem with everything it depends on (the *dependency prelude*), a mechanical attempt (the original text resubmitted unchanged under the target toolchain), and an agent loop when that fails. |
| **Archangel** | The entailment gate (Gate 2) and its daemon (`gate2/`). |
| **Bridge** | `public/local-claude-bridge.mjs`: the local process that runs the Claude CLI agent with its MCP servers, hosts the harness routes (`/archangel-translate`, `/archangel-recurse`) and the governor. |
| **Governor** | The bridge's MCP proxy the agent's Leak IV calls pass through, so the harness sees every compile result and runs Gate 2 itself. The agent has no Gate 2 tool. |
| **Recursion engine** | `/archangel-recurse`: walks the queue file by file, mechanical attempt first, agent second, banking each success. |
| **Queue** | `data/queue-<source>.json` and the console (`app/page.tsx`): every entry to translate with its status. |
| **Corpus** | The source library at its own toolchain, checked out under `infra/`. Today: [equational_theories](https://github.com/teorth/equational_theories) at `e218ce18` on Lean v4.29.1. |
| **Exports** | `lean4export` dumps of an original module's declarations (`data/exports/<module>.ndjson`), corpus-scoped, which Gate 2 replays. |
| **Leak IV / Leak I** | The verifier (`verify_full_script`) and the search service (loogle + moogle), both running on the Tengoku tree. |

## Pipeline panel (run everything from the console)

The console at http://localhost:3000 has a **Pipeline** panel that owns the
whole local pipeline, so nothing needs a terminal after `pnpm dev`:

- **Local services** — Leak IV (verifier), Gate 2 (Archangel), Leak I (loogle)
  and a private bridge, each with start/stop and a live log. They import
  `Tengoku.All` from a *cache-pinned clone* of the tree (`~/tengoku-cache`,
  made with `scripts/pin.sh`), which is never compiled.
- **Tree cache** — check whether a newer nightly cache is published, and
  refresh the clone to it (download + replay check only). Restart the services
  afterwards so they load the new oleans.
- **Promote loop** — `scripts/promote-loop.sh` in the *working* tree: turns
  quiet staging files into trusted modules, commits and pushes.
- **Recursion run** — `scripts/run-recurse.mjs` against the private bridge,
  scoped to all pending entries, one file, or one entry; progress, per-outcome
  counts and the live log. Stop aborts the run at the bridge.
- **Configuration** — paths, ports and the bridge token, saved to
  `data/pipeline-config.json` (git-ignored).

Every process is spawned detached with a pid file and log under
`data/pipeline/`, so it survives closing the tab or reloading the dev server.
The API (`/api/pipeline`) only answers requests whose Host is localhost.

## Cloud translation (unattended, on GitHub Actions)

Every self-contained library (`data/exports/<key>/setup.ci.json`) is translated on runners, with no laptop and no
Next.js app:

| Piece | What it does |
| --- | --- |
| `.github/workflows/translate.yml` | One library in N shards (a hash of the source file picks each entry's shard). Each shard hosts its own Leak IV and Archangel on the tree's attested cache, as a separate user, and runs the recursion engine through `scripts/queue-server.mjs`, a headless `/api/queue`. Mode `mechanical` needs no Claude; mode `agent` runs the agent on what the mechanical pass could not bank. |
| `.github/workflows/translate-all.yml` | The loop: every 15 minutes, and after each library run, a mechanical pass for every library with work left, then agent passes (one library at a time). Then it flushes the bank into tengoku PRs. |
| `data/translate/<key>.jsonl` | Every entry outcome, run after run, **with the reason and the text behind it** (see [Verdict records](#verdict-records)). Settled entries are never redone; an entry the mechanical pass could not bank waits for the agent. |
| `data/translate/<key>.status.json` | Per mode: what the last run selected and what is left. |
| `data/bank/<key>/<run>.jsonl` | Verified staging records waiting for their tengoku PR (`scripts/bank-flush.mjs`: per-PR staging files, signed off, auto-merge). Sent files move to `sent/` with their PR links. |

Two repository secrets unlock the rest:

- `CLAUDE_CODE_OAUTH_TOKEN`: the agent, billed to a Claude subscription. Run `claude setup-token` (a one-year
  token), then `gh secret set CLAUDE_CODE_OAUTH_TOKEN -R competemath/emissary-archangel`. A usage limit only
  defers entries; the loop picks them up again later.
- `TENGOKU_BOT_TOKEN`: a fine-grained token (Contents and Pull requests read/write on competemath/tengoku) that
  opens the content PRs. Without it the bank stays committed here.

Watch it: `gh run list -R competemath/emissary-archangel --workflow translate.yml`, or the status files.

## Layout

```
app/                 Next.js console and the banking API (app/api/queue)
components/, lib/    console UI, MCP client, queue helpers
public/local-claude-bridge.mjs   the bridge (downloaded by users; also served by the app)
gate2/               the Archangel Gate 2 daemon: server.py, lsp_driver.py, Vendor/*.lean
infra/leak-iv-4291   the source-toolchain verifier (submodule; used to check reconstructions)
infra/equational-theories-manifest.jsonl   the corpus's theorem manifest
data/                queue files (run state)
```

Not in git (built or cloned locally, see below): `infra/equational-theories-4291/repo`
(the corpus checkout), `infra/lean4export` (the exporter built on the corpus's
toolchain), `data/exports/` and `data/recurse-prefix-cache.json` (run caches).

## Running it

Prerequisites: Node 22 + pnpm, Python 3.11+, `elan` with the corpus toolchain
(v4.29.1) and Tengoku's (v4.34.0-rc2), a checkout of the Tengoku tree with
its build in place (`scripts/cache.sh get` there), and the Claude CLI logged
in (the agent runs through it).

1. **Sources** — `sources.json` lists every library the pipeline can
   translate (repo, commit, its own toolchain, lean_lib roots). A source is
   set up once and is then self-contained:
   ```bash
   node scripts/setup-source.mjs carleson        # one source
   scripts/setup-sources.sh                       # every registered source, one at a time
   ```
   That clones the repo at its commit under `infra/<key>/repo`, installs its
   toolchain, builds it (`lake exe cache get` + `lake build` of the modules
   that carry records), builds `lean4export` for that toolchain under
   `infra/lean4export/<toolchain>/`, writes one Gate 2 export and corpus
   closure per module under `data/exports/<key>/`, seeds
   `data/queue-<key>.json` from the tree's `data/tentative/<key>.jsonl`, and
   deletes the build — afterwards only the exports and the source files are
   read, so one library's build is on disk at a time. The runner uninstalls a
   toolchain once its last library is done. To add a library: a record in
   `sources.json` (and in the tree's `schemas/sources.json`), then set it up.
   On runners, `setup-auto.yml` does the setting up: give it the key and it counts the library's records and starts
   `setup-libraries.yml` (one job) for a small library, or `setup-sharded.yml` for a large one. The sharded route
   compiles the library first, in as many 5-hour rounds as it takes (each carries on from the last round's build), and
   splits the exports across runners only once the build is complete. `mode=staged` forces that route for a library
   that ran out of time in one job; `dry_run=true` prints the plan and starts nothing.
2. **Exporter** — built by the step above; by hand,
   `scripts/build-lean4export.sh <toolchain> [dest]` picks the lean4export
   commit that pins that toolchain.
3. **Gate 2 daemon** (`gate2/`):
   ```bash
   cd gate2 && lake update && (cd .lake/packages/tengoku && scripts/cache.sh get) && lake build
   python3 -m venv venv && venv/bin/pip install -r requirements.txt
   PORT=7872 GATE2_TREE_IMPORT=Tengoku.All EMISSARY_OLD_EXPORT=../data/export.ndjson venv/bin/python server.py
   ```
   Tools: `gate2_verify_entailment`, `gate2_list_dependencies`, `gate2_sync`
   (pull the tree, fetch its cache, rebuild, restart the resident elaborator).
4. **Leak IV and Leak I on the tree** — the `tengoku-env` branches of
   [leak-iv](https://github.com/mikael-bashir/leak-iv) and
   [leak-i](https://github.com/mikael-bashir/leak-i); each has a
   `tengoku_sync` tool.
5. **Console** — `pnpm install && pnpm dev`, open it, register the three
   MCP servers (Leak IV, Leak I, Archangel), copy the bridge setup command it
   shows (it carries `EMISSARY_APP_ROOT`, the token and the allowed origin),
   run it in a terminal, pick the source in the pipeline panel, then
   **Recurse**.

Every bank writes `data/staging/<source>.jsonl` in the tree checkout
(`TENGOKU_STAGING_REPO`, default `../compete-math/tengoku`), runs promotion
there, and commits.

### Environment

| Variable | Used by | Default |
|---|---|---|
| `EMISSARY_APP_ROOT` | bridge | this checkout when served from `public/` |
| `GATE2_EXPORTS_DIR` | bridge | `<root>/data/exports` |
| `LEAN4EXPORT_BIN` | bridge | `<root>/infra/lean4export/.lake/build/bin/lean4export` |
| `CORPUS_ROOT_EQUATIONAL_THEORIES` | bridge | `<root>/infra/equational-theories-4291/repo` |
| `RECURSE_PREFIX_CACHE_PATH` | bridge | `<root>/data/recurse-prefix-cache.json` |
| `QUEUE_APP_URL` | bridge | `http://localhost:3000` |
| `BRIDGE_TOKEN`, `PORT`, `ALLOWED_ORIGINS` | bridge | random token, 4123, localhost |
| `TENGOKU_STAGING_REPO` | app | `../compete-math/tengoku` |
| `GATE2_TREE_IMPORT`, `EMISSARY_OLD_EXPORT`, `PORT` | gate2 | `Tengoku.All`, `gate2/data/export.ndjson`, 7861 |

## What the agent is and is not allowed

- It compiles only through `verify_full_script`; local `lean`/`lake`/`elan`
  and network commands are blocked by hooks, and every run starts in a
  throwaway working directory with no memory of earlier runs.
- It never calls Gate 2: the harness runs it on every Leak IV pass and
  appends the verdict to the same tool result.
- It must keep the original's names (Gate 2 shares them with the replayed
  original); a name that already exists in the target environment with a
  different definition ends the entry as untranslatable.


## PR mode for the Tengoku tree

Tengoku's `main` branch ruleset blocks all direct pushes; in production, content lands strictly via pull requests (`intake`/`extend` bundle PRs from the bump factory, or `bank-flush.mjs` staging PRs on runners). Locally, without PR mode the legacy banking hook wrote to a local `data/staging/<library>.jsonl` checkout; set **Via pull requests** to `1` in
the Pipeline panel (or `TENGOKU_VIA_PRS=1`) and nothing touches `main` any more:
records collect in an ignored `<tree>/.bank/<library>/` batch file and every
batch (200 records or 10 minutes, whichever first) becomes one content PR with a
per-PR staging file, signed off and set to auto-merge; the loop opens one
promotion PR per source file and waits for each merge. A name already on
`main` is refused here rather than duplicated, and a batch whose PR could not
be opened stays under `.bank/<library>/failed/`. Promotion PRs are accepted by
the gate only when the `gh` login on this machine is the tree's `TENGOKU_BOT`.

## How to cite

Cite the version you used. [10.5281/zenodo.23047570](https://doi.org/10.5281/zenodo.23047570) stands for every
version (it resolves to the newest); each release also has its own DOI, on its release page.

```bibtex
@misc{emissary_archangel,
  author    = {Bashir, Mikael},
  title     = {Emissary-Archangel: translating verified Lean theorems into one tree, checked twice},
  publisher = {Zenodo},
  year      = {2026},
  doi       = {10.5281/zenodo.23047570},
  url       = {https://doi.org/10.5281/zenodo.23047570}
}
```

## Funding and affiliation

Emissary-Archangel is one of the services of [CompeteMath](https://competemath.com/about), founded by a single individual. CompeteMath has no intention of generating income with any of its projects. CompeteMath is not affiliated with, nor does it support, any particular organization, corporate entity, or political group. Anyone considering donating or partnering with us should know that Emissary-Archangel will not allow any influence over the governance of this repository, nor its accessibility, the integrity of its contents, or its goals.

## Licence

Apache-2.0 ([LICENSE](LICENSE)), the same as [Tengoku](https://github.com/competemath/tengoku). The libraries it
translates keep their own licences, recorded per record in Tengoku.

## Verdict records

What each mechanism catches can only be measured if its verdicts are kept. A ledger row is the outcome plus *why*, with the words of the mechanism
that decided (`lib/ledger-row.mjs` builds it from the bridge's `entry-result` frame):

| Field | Meaning |
| --- | --- |
| `reason` | A short code: a Gate 2 reason (`name_collision`, `kernel_error`, `old_name_not_in_export`, `export_unavailable`, …), or `compile_error` (Gate 1 refused the unchanged text), `lint_refused`, `content_lint`, `known_collision`, `leak_clash`, `prefix_known_broken`, `infra_blocked`, `agent_banked`, `agent_unavailable`, `agent_gave_up`, `unexpected_error` |
| `detail` | The text behind it, at most 900 characters: Gate 2's own `GATE2_FAIL` block (for a `name_collision` it ends in `First differences: <name>: export type = … \| native type = …`), the first compile error, the lint reasons |
| `names` | The declarations involved (at most 8) |
| `gate2Rejections` | For an entry the agent worked on: the Gate 2 refusals it met before it banked or gave up (at most 3, each with its text). This is where "the agent's first try meant something different and Gate 2 said so" shows up |

An entry that waits for the agent says why the mechanical attempt failed (`compile_error` with the first error, or a Gate 2 reason with its text), not only
that it is `deferred-agent`. Rows written before this carry only the outcome.

```bash
# how often Gate 2 refused a script that compiled, by reason
jq -r 'select(.outcome=="untranslatable" or .reason=="kernel_error") | .reason' data/translate/*.jsonl | sort | uniq -c | sort -rn
# every name collision with its first differences
jq -r 'select(.reason=="name_collision") | "\(.name)\t\(.detail)"' data/translate/*.jsonl
# what the agent was told before it succeeded
jq -c 'select(.gate2Rejections) | {name, outcome, gate2Rejections}' data/translate/*.jsonl
```

The bump pipeline (`scripts/bump/gate2_batch.py`) keeps the same for a library rebuilt on a new toolchain: its `gate2-results.json` has `rejections` (the
first 400 refusals with reason, names and first differences; the rest are counted in `total`), kept as long as the shard artifact (90 days).
