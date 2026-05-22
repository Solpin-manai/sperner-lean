# Sperner's Lemma Formalization

A Lean 4 / Mathlib formalization of Sperner's lemma, a fundamental result in combinatorial topology.

**Status:** work in progress — see [Current Status](#current-status) below for the precise inventory of completed lemmas, mechanical `sorry`s blocked on a Mathlib API drift, and open mathematical `sorry`s.

## Project Structure

```
sperner-lean/
├── lakefile.toml            # Lake build configuration
├── lean-toolchain           # Pinned to leanprover/lean4:v4.27.0-rc1
├── Mathlibb.lean            # Root library file
└── Mathlibb/
    ├── Triangulation.lean   # Standard-simplex triangulation properties
    ├── Boundary.lean        # Boundary complex on a coordinate hyperplane
    ├── Adjacency.lean       # Facet adjacency / containing-simplex lemmas
    └── Sperner.lean         # Main theorem (`strong_sperner`)
```

The four `.lean` files at the repository root (`Adjacency.lean`, `Adjacency_v2.lean`, `Boundary.lean`, `Sperner.lean`) are pre-refactor scratch versions kept for diff reference; they are **not** part of the active library (`lakefile.toml` only globs the `Mathlibb.*` namespace).

## Building

```bash
lake exe cache get   # pulls pre-built Mathlib .oleans
lake build           # builds the Mathlibb library
```

Build verified module-by-module on `lean4:v4.27.0-rc1` / Mathlib `master @ c752ef944eba` (the rev pinned in `lake-manifest.json`).

## Main Result

### Sperner's Lemma (`strong_sperner`)

For any Sperner-colored triangulation of the standard n-simplex, the number of panchromatic
(rainbow) simplices is **odd** (and hence at least 1).

```lean
theorem strong_sperner {S : SimplicialComplex ℝ (Fin (m + 1) → ℝ)} {c : E → Fin (m + 1)}
    (hSspace : S.space = stdSimplex ℝ (Fin (m + 1)))
    (hSfin : S.faces.Finite)
    (hc : IsSpernerColoring S c) :
    Odd {s ∈ S.faces | IsPanchromatic c s}.ncard
```

## Current Status

### Complete

- Project structure and Mathlib integration; `lake build` succeeds module-by-module up to remaining `sorry`s.
- Core definitions: `IsSpernerColoring`, `IsPanchromatic`, `IsAlmostPanchromatic`, `proj`, `projLinear`, `IsFacetOf`, `containingSimplices`, `OnGeometricBoundary`.
- `Mathlibb/Boundary.lean`:
  - `proj_injective_on_hyperplane` — `proj k` is injective on `{x | x k = 0}`.
  - `proj_preserves_affine_independence` — affine independence transfers through `projLinear k` for points on the hyperplane. (Proof landed via `affineIndependent_iff_linearIndependent_vsub` + `LinearIndependent.map_injOn` + a `Submodule.span_induction` showing the relevant span lies inside the hyperplane subspace.)
  - `boundary.indep` — affine-independence field of the boundary complex (delegates to `proj_preserves_affine_independence`).
  - `boundary_finite` — the boundary of a finite complex is finite.
- `Mathlibb/Adjacency.lean`:
  - `affineIndependent_on_hyperplane_card_le`
  - `simplices_same_side_eq`

### Mechanical `sorry`s — Mathlib API drift (4.26 → 4.27)

The following five proofs were complete on `lean4:v4.26.0-rc1` and broke purely on syntactic API drift after the toolchain bump. The previous proofs are preserved in git history; each `sorry` carries a `TODO(api-drift-4.27)` comment naming the specific drift. None of these require new mathematics.

| File | Theorem | Drift class |
|------|---------|-------------|
| [Boundary.lean:145](Mathlibb/Boundary.lean#L145) | `boundary.empty_notMem` | `rintro` over set-comprehension membership |
| [Boundary.lean:150](Mathlibb/Boundary.lean#L150) | `boundary.down_closed` | same `rintro` + `Finset` repr |
| [Boundary.lean:153](Mathlibb/Boundary.lean#L153) | `boundary.inter_subset_convexHull` | `use s ∩ t` no longer fills `⊆` directly |
| [Boundary.lean:158](Mathlibb/Boundary.lean#L158) | `boundary_vertices_subset` | `Set.mem_setOf` unfolding needed before `rintro` |
| [Boundary.lean:164](Mathlibb/Boundary.lean#L164) | `boundary_vertex_preimage` | same destructuring drift |

### Open mathematical `sorry`s

These are the real research-side gaps.

| File | Theorem | What it needs |
|------|---------|---------------|
| [Boundary.lean:172](Mathlibb/Boundary.lean#L172) | `space_boundary` | Convex-hull projection identity for `stdSimplex`. |
| [Sperner.lean:237](Mathlibb/Sperner.lean#L237) | `panchromatic_has_unique_almost_facet` (final case) | Duplicate-color argument. |
| [Sperner.lean:277](Mathlibb/Sperner.lean#L277) | `non_panchromatic_has_two_almost_facets` | Pigeonhole on the missing-color choice. |
| [Sperner.lean:299](Mathlibb/Sperner.lean#L299) | `strong_sperner` (inductive step) | Handshaking parity argument tying interior/boundary counts together. |
| [Triangulation.lean:101](Mathlibb/Triangulation.lean#L101) | (purity / interior axiom) | Standard-simplex triangulation property. |
| [Triangulation.lean:128](Mathlibb/Triangulation.lean#L128) | (purity / interior axiom) | Standard-simplex triangulation property. |
| [Triangulation.lean:141](Mathlibb/Triangulation.lean#L141) | (purity / interior axiom) | Standard-simplex triangulation property. |
| [Triangulation.lean:154](Mathlibb/Triangulation.lean#L154) | (purity / interior axiom) | Standard-simplex triangulation property. |
| [Triangulation.lean:168](Mathlibb/Triangulation.lean#L168) | (purity / interior axiom) | Standard-simplex triangulation property. |

## Proof Strategy

The proof follows the classical "door-counting" or "handshaking" argument:

1. **Base case (n=0)**: A 0-simplex has exactly 1 panchromatic face (itself).

2. **Inductive step**:
   - Define incidences between n-simplices and their 0-almost-panchromatic (n-1)-facets.
   - **Counting by facets**: Boundary facets appear in 1 simplex, interior facets in 2.
   - **Counting by simplices**: Panchromatic simplices have 1 such facet, others have 0 or 2.
   - **Parity**: `|panchromatic| ≡ |boundary 0-almost facets| (mod 2)`.
   - **Induction**: Boundary facets biject with panchromatic faces of the lower-dimensional boundary complex.

## Key Missing Mathlib Lemmas

To complete this formalization, the following pieces of supporting theory are needed (some may already exist in Mathlib under different names — PRs welcome):

1. **Triangulation purity**: In a triangulation of an n-simplex, every face extends to an n-face.
2. **Relative interior theory**: Distinct simplices in a complex have disjoint relative interiors.
3. **Half-space uniqueness**: Two simplices sharing a facet and extending to the same side must be equal.
4. **Convex-hull projection for the standard simplex**: The projection `proj k` maps the `k`-th face of `stdSimplex ℝ (Fin (m + 1))` onto `stdSimplex ℝ (Fin m)` (needed for `space_boundary`).

## Contributing

This is personal research; there is no SLA on issues or PRs. If you spot something interesting (especially around the API-drift `sorry`s, which are mechanical), feel free to open an issue or PR — but expect responses on a best-effort basis.

## License

[Apache License 2.0](LICENSE). Some files derive from Mathlib (notably the original `Sperner.lean` skeleton credits Yaël Dillies and Bhavik Mehta); their original Apache 2.0 license is preserved in the file headers.

## References

- Sperner, E. (1928). "Neuer Beweis für die Invarianz der Dimensionszahl und des Gebietes." *Abh. Math. Sem. Univ. Hamburg* 6, 265–272.
- Su, F. E. (1999). "Rental Harmony: Sperner's Lemma in Fair Division." *Amer. Math. Monthly* 106, 930–942.
