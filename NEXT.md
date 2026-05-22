# Next steps

## Just closed (verified by `lake build Mathlibb.Boundary` — 0 errors)

- `proj_preserves_affine_independence` ([Mathlibb/Boundary.lean](Mathlibb/Boundary.lean)) — complete proof.
- `boundary.empty_notMem` — closed via `intro` + `obtain` + `Finset.image_eq_empty` substitution.
- `boundary.down_closed` — closed via substantive rewrite (Mathlib changed the signature to require `t.Nonempty` as a third argument; the preimage finset's nonemptiness is lifted from `t'.Nonempty`).
- `boundary_vertices_subset` — rewritten from scratch (Mathlib's `vertices` definition changed from `{v | ∃ s ∈ faces, v ∈ s}` to `{v | {v} ∈ faces}`; new proof exhibits the witness via `down_closed` of a singleton subset).
- `boundary_vertex_preimage` — same rewrite.
- **`boundary.inter_subset_convexHull` — closed** via calc-style proof. The new Mathlib signature is a direct set inclusion `convexHull ↑s ∩ convexHull ↑t ⊆ convexHull (↑s ∩ ↑t)`. Proof: lift `S.inter_subset_convexHull hs ht` through `proj k '' _` using `Set.image_mono` (the new name for the deprecated `Set.image_subset`), commute with `convexHull` via an explicit `IsLinearMap ℝ (proj k)` (avoiding the FunLike coercion mismatch with `projLinear k`), then `InjOn.image_inter` on the hyperplane to commute image with intersection. Convexity of the hyperplane `{x | x k = 0}` is proven inline by direct unfolding.

**All five "API drift" sorries in Boundary.lean are now closed.** Only `space_boundary` remains in that file (and it was never API drift — it's real research math).

## What this turned out to be (not what NEXT.md previously claimed)

The original NEXT.md classified all five remaining `Boundary.lean` sorries as "mechanical API drift" — `rintro` patterns that stopped auto-unfolding. That diagnosis was **wrong for 4 out of 5**. The actual situation is that between lean4 4.26 and 4.27 (more precisely, the Mathlib master pinned to each), Mathlib's `SimplicialComplex` structure changed shape:

- `down_closed`'s signature gained a `t.Nonempty` argument.
- `inter_subset_convexHull` changed from an existential (face whose image is the intersection) to a direct convex-hull set inclusion.
- `vertices` changed from `{v | ∃ s ∈ faces, v ∈ s}` to `{v | {v} ∈ faces}`.

Each of these required real proof rewriting, not just intro reshuffling. The single proof that was purely mechanical (`empty_notMem`) is closed.

## Remaining sorries (all real research-side math, no more API drift)

| File:line | Theorem | What it needs |
|---|---|---|
| [Boundary.lean:266](Mathlibb/Boundary.lean#L266) | `space_boundary` | Convex-hull projection identity: `proj k` maps the `k`-th face of `stdSimplex ℝ (Fin (m+1))` onto `stdSimplex ℝ (Fin m)`. Most contained next-step; similar shape to the just-closed `inter_subset_convexHull`. |
| [Adjacency.lean](Mathlibb/Adjacency.lean) | `num_containing_simplices_boundary` | Triangulation purity + half-space uniqueness. |
| [Adjacency.lean](Mathlibb/Adjacency.lean) | `num_containing_simplices_interior` | Hyperplane separation theory. |
| [Sperner.lean](Mathlibb/Sperner.lean) | `non_panchromatic_has_two_almost_facets` | Pigeonhole on the missing-color choice. |
| [Sperner.lean](Mathlibb/Sperner.lean) | `strong_sperner` (inductive step) | Handshaking parity argument tying interior and boundary counts together. |
| [Triangulation.lean](Mathlibb/Triangulation.lean) | 5 axiom-shaped sorries | Standard-simplex triangulation properties. |

## Verification loop

```powershell
cd C:\Users\Precision 7510\Desktop\Projects\sperner-lean
lake build Mathlibb.Boundary   # green, only `space_boundary` warns sorry
lake build                      # full library
```

If you've never built before in this clone: `lake exe cache get` first (downloads pre-built Mathlib `.olean`s; otherwise it's a 30–60 min from-source build).

## Suggested order

1. **`space_boundary`** — most self-contained remaining sorry. Strategy: characterize `(S.boundary k).space` as `proj k '' (S.space ∩ {x | x k = 0})`, then evaluate using `S.space = stdSimplex` to derive `stdSimplex (Fin m)`. Likely 30–60 LOC, using the same `IsLinearMap`/`InjOn.image_inter` machinery proven in `inter_subset_convexHull`.
2. The two `Adjacency.lean` sorries need triangulation purity machinery that may not exist in Mathlib yet — significantly harder.
3. `strong_sperner` is the famous theorem (door-counting / handshaking parity). Depends on everything above.

## Lessons from this round

- **Pin Mathlib. Treat every `lake update` as a potential breakage event.** The semantic-change shocks (`vertices` def, `down_closed` signature, `inter_subset_convexHull` shape, `Set.image_subset` deprecation, the `Set.image_inter` vs `InjOn.image_inter` split) all came from Mathlib master moving. `lake-manifest.json` pins a rev only *after* an update.
- **Lean's error messages are precise; the underlying API churn is not.** Reading the upstream Mathlib `Basic.lean` to see the *current* structure shape saved hours of guessing. Always go to the source.
- **Don't trust "mechanical" labels on stale sorries.** If a sorry has sat across a Mathlib bump cycle, assume the API moved underneath it. The "1–2 hour mechanical fix" classification from a previous session was wrong for 4 of 5.
- **The `IsLinearMap` workaround for FunLike mismatch.** `(projLinear k).image_convexHull` produces `⇑(projLinear k)` which doesn't unify with `proj k`. Building `IsLinearMap ℝ (proj k)` directly avoids the coercion entirely.
