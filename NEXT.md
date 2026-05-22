# Next steps

## Just closed (verified by `lake build Mathlibb.Boundary` — 0 errors)

- `proj_preserves_affine_independence` ([Mathlibb/Boundary.lean](Mathlibb/Boundary.lean)) — complete proof.
- `boundary.empty_notMem` — closed via `intro` + `obtain` + `Finset.image_eq_empty` substitution.
- `boundary.down_closed` — closed via substantive rewrite (Mathlib changed the signature to require `t.Nonempty` as a third argument; the preimage finset's nonemptiness is lifted from `t'.Nonempty`).
- `boundary_vertices_subset` — rewritten from scratch (Mathlib's `vertices` definition changed from `{v | ∃ s ∈ faces, v ∈ s}` to `{v | {v} ∈ faces}`; new proof exhibits the witness via `down_closed` of a singleton subset).
- `boundary_vertex_preimage` — same rewrite.

## What this turned out to be (not what NEXT.md previously claimed)

The original NEXT.md classified all five remaining `Boundary.lean` sorries as "mechanical API drift" — `rintro` patterns that stopped auto-unfolding. That diagnosis was **wrong for 4 out of 5**. The actual situation is that between lean4 4.26 and 4.27 (more precisely, the Mathlib master pinned to each), Mathlib's `SimplicialComplex` structure changed shape:

- `down_closed`'s signature gained a `t.Nonempty` argument.
- `inter_subset_convexHull` changed from an existential (face whose image is the intersection) to a direct convex-hull set inclusion.
- `vertices` changed from `{v | ∃ s ∈ faces, v ∈ s}` to `{v | {v} ∈ faces}`.

Each of these required real proof rewriting, not just intro reshuffling. The single proof that was purely mechanical (`empty_notMem`) is closed.

## Still open

| File:line | Theorem | Why it's hard |
|---|---|---|
| [Boundary.lean:139](Mathlibb/Boundary.lean#L139) (the `boundary` def's `inter_subset_convexHull` field) | `inter_subset_convexHull` | Mathlib changed to a set-inclusion goal. Need `convexHull_image (projLinear k)` to commute the convex hull with the projection, then `Finset.image_inter_of_injOn` using injectivity of `proj k` on the hyperplane (the union `↑s ∪ ↑t` of the two source finsets), then `S.inter_subset_convexHull hs ht`. Proof sketch is workable but ~15-25 LOC. |
| [Boundary.lean:221](Mathlibb/Boundary.lean#L221) | `space_boundary` | Real math: convex-hull projection identity for `stdSimplex`. |

## Verification loop

```powershell
cd C:\Users\Precision 7510\Desktop\Projects\sperner-lean
lake build Mathlibb.Boundary
```

If you've never built before in this clone: `lake exe cache get` first (downloads pre-built Mathlib `.olean`s; otherwise it's a 30-60 min from-source build).

## Remaining real sorries (not API drift)

These were `sorry` before I started and remain `sorry` — actual mathematical work:

| File | Theorem | Issue |
|---|---|---|
| `Boundary.lean` | `space_boundary` | Needs convex hull projection theory |
| `Adjacency.lean` (Mathlibb/) | `num_containing_simplices_boundary` | Needs triangulation purity + half-space uniqueness |
| `Adjacency.lean` (Mathlibb/) | `num_containing_simplices_interior` | Needs hyperplane separation theory |
| `Sperner.lean` (Mathlibb/) | `non_panchromatic_has_two_almost_facets` | Partial; needs duplicate color argument |
| `Sperner.lean` (Mathlibb/) | `strong_sperner` (inductive step) | Needs handshaking parity argument |
| `Triangulation.lean` (Mathlibb/) | Five sorries | Needs `Mathlibb/Triangulation.lean` reading |

## Suggested order

1. **First**: clear the API drift (5 sorries above). All five have the same shape — fix one, the pattern transfers to the others. ~1–2 hours of focused work.
2. **Then**: pick one real sorry. `boundary_finite` is already done; `space_boundary` is the next most contained one in `Boundary.lean` (already has the strategy: convex hull commutes with linear projection).
3. **The famous theorem**: `strong_sperner` itself is the door-counting / handshaking parity argument outlined in the README.
