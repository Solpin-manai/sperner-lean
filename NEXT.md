# Next steps

## Just closed

`proj_preserves_affine_independence` in [Mathlibb/Boundary.lean](Mathlibb/Boundary.lean) — complete proof, type-checked by Lean 4.27.0-rc1 / Mathlib master.

## API drift introduced by lean4 4.26 → 4.27 bump

When this file was last fully built, the toolchain was `lean4:v4.26.0-rc1`. The current `lean-toolchain` is `v4.27.0-rc1`, and several proofs that previously worked are now broken. They've been temporarily marked with `sorry` and `TODO(api-drift-4.27):` comments. Original proofs are in git history at commit `66ab9db` (initial Sperner) and `2e6146e` (refactor).

### Punch list

| Location | What broke | Likely fix |
|---|---|---|
| `Boundary.lean` `empty_notMem` | `rintro _ ⟨s, hs, -, rfl⟩` no longer auto-unfolds `∈ {s' \| ...}` | Insert `simp only [Set.mem_setOf_eq]` before the rintro, or use `intro h; obtain ⟨s, hs, _, rfl⟩ := h`. |
| `Boundary.lean` `down_closed` | Same destructuring issue + Finset internal repr exposed | Same prelude; also the `let t := s.filter ...` block likely still works once the rintro is fixed. |
| `Boundary.lean` `inter_subset_convexHull` | `use s ∩ t` no longer fills the multi-part goal directly | `refine ⟨s ∩ t, ?_, ?_, ?_⟩` and prove each obligation explicitly. |
| `Boundary.lean` `boundary_vertices_subset` | `rcases hs' with ⟨s, hs, _, rfl⟩` on `hs' : s' ∈ (S.boundary k).faces` | Add `simp only [boundary, Set.mem_setOf_eq] at hs'` first. |
| `Boundary.lean` `boundary_vertex_preimage` | Same | Same prelude. |

### Verification loop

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
