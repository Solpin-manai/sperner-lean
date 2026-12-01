# sperner-lean — Claude Code project notes

A **Lean 4 / Mathlib** formalization of **Sperner's lemma** (combinatorial topology). This is a
proof-assistant project, not a service: there is nothing to deploy, and "done" means *the build
is green and the `sorry`s are gone*, not that something is running.

Subject to the machine-wide **System Engineer Protocol**
(`Desktop\Projects\mixed\system-engineer\PROTOCOL.md`).

## ⏯ RESUME HERE

**The proof is complete** (2026-12-02, branch `claude/s139-ispat`, commit `8206e0e`):
`python tools/check_complete.py` prints `COMPLETE`. `Geometry.Triangulation.sperner` depends only
on `propext`, `Classical.choice`, `Quot.sound`; there is no `sorry` and no `axiom` in `Mathlibb/`;
`tools/Statement.lean` was not touched. The branch is local: not pushed, not merged.

**Read `NEXT.md` first** — it is the live source of truth: the measured state, the proof plan
with every lemma ticked, and what was learned.

State as measured 2026-12-02 (after a full `lake build`, not from prose):

| file | `sorry` | content |
|---|---|---|
| `Mathlibb/Triangulation.lean` | 0 | the structure; a facet lies in one top simplex on the boundary, in two inside |
| `Mathlibb/Boundary.lean` | 0 | the boundary complex and `space_boundary` |
| `Mathlibb/Sperner.lean` | 0 | door counting and `Triangulation.sperner` |

`Mathlibb/Adjacency.lean` was deleted (an unused re-export layer that had never compiled against
the pinned Mathlib).

**Toolchain is pinned:** `leanprover/lean4:v4.27.0-rc1` (`lean-toolchain`). Do not bump it
casually — see the gotcha below.

## Layout, and a trap in it

The real library is **`Mathlibb/`** (`Triangulation`, `Boundary`, `Sperner`), rooted
at `Mathlibb.lean` and built by `lakefile.toml` (`globs = ["Mathlibb.*"]`).

⚠️ **There are ALSO root-level copies** — `Boundary.lean`, `Adjacency.lean`, `Sperner.lean`,
plus `Adjacency_v2.lean` (7 `sorry`s) and helper scripts (`add_axioms.py`, `fix_adjacency.py`,
`fix_with_axioms.py`). These are **not** what `lake build` compiles. Editing a root-level file
and seeing the build stay unchanged is the expected failure here — **work in `Mathlibb/`.**
(Whether the root copies should be deleted is an open call, not something to do silently.)

## Build

```bash
lake env lean Mathlibb/Sperner.lean   # type-check one file, fast, writes no .olean
lake build Mathlibb.Sperner           # needed before a file that imports it is checked
python tools/check_complete.py        # the definition of done (run after `lake build`)
```

## Gotchas

- **Mathlib API drift is the dominant time-sink, and it masquerades as broken proofs.** Between
  the Mathlib pinned to lean 4.26 and 4.27 the `SimplicialComplex` structure *changed shape*:
  `down_closed` gained a `t.Nonempty` argument, `vertices` changed from `{v | ∃ s ∈ faces, v ∈ s}`
  to `{v | {v} ∈ faces}`, `inter_subset_convexHull` became a direct set inclusion, and
  `Set.image_subset` was renamed `Set.image_mono`. A proof that "suddenly stopped working" is
  usually a changed signature, not a wrong argument.
- **NEXT.md's own prior diagnosis was wrong and says so.** It had classified all five
  `Boundary.lean` sorries as "mechanical API drift"; 4 of 5 needed substantive rewrites. Trust
  the file's *current* section, and if you re-diagnose something, correct the file rather than
  reasoning around it.
- **A file that never compiled looks like a file with a few `sorry`s.** Before 2026-12-02
  `lakefile.toml` listed three modules and `Triangulation.lean` imported a Mathlib module that no
  longer exists, so `Triangulation`, `Adjacency` and `Sperner` had never been type-checked against
  the pin; the old proofs in `Sperner.lean` had a dozen errors. Count `sorry`s only after a build.

## Project facts

- **Stack:** Lean 4 + Mathlib (Lake). No runtime, no deploy, no secrets.
- **Canonical location:** `Desktop\Projects\mixed\sperner-lean\`
- **Remote:** `Solpin-manai/sperner-lean`
- **Source-of-truth doc:** `NEXT.md` (+ `README.md` for the reader-facing inventory)

## Move surgery

If this folder is renamed or moved, re-path the Claude memory store at
`~/.claude/projects/<encoded-path>/` **before** reopening Claude here (PROTOCOL §6, INCIDENTS
I-05 / I-19). Encoding: every non-alphanumeric character becomes `-`. Current encoded path:

`C--Users-Precision-7510-Desktop-Projects-mixed-sperner-lean`
