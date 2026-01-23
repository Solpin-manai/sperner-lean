# Sperner's Lemma Formalization

A Lean 4 / Mathlib formalization of Sperner's lemma, a fundamental result in combinatorial topology.

## Project Structure

```
mathlibb/
├── lakefile.toml          # Lake build configuration
├── lean-toolchain         # Lean version specification
├── Mathlibb.lean          # Root library file
└── Mathlibb/
    ├── Boundary.lean      # Boundary complex definitions
    ├── Adjacency.lean     # Facet adjacency properties
    └── Sperner.lean       # Main theorem
```

## Building

```bash
lake update
lake build
```

## Main Results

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

### ✅ Complete
- Project structure and Mathlib integration
- Core definitions (`IsSpernerColoring`, `IsPanchromatic`, `IsAlmostPanchromatic`)
- `panchromatic_has_unique_almost_facet` - fully proved
- `boundary_finite` - fully proved
- `proj_injective_on_hyperplane` - fully proved

### 🔧 In Progress (marked with `sorry`)
| File | Theorem | Issue |
|------|---------|-------|
| [Boundary.lean](Mathlibb/Boundary.lean) | `indep` (in `boundary` def) | Needs affine independence transfer through linear maps |
| [Boundary.lean](Mathlibb/Boundary.lean) | `space_boundary` | Needs convex hull projection theory |
| [Adjacency.lean](Mathlibb/Adjacency.lean) | `num_containing_simplices_boundary` | Needs triangulation purity + half-space uniqueness |
| [Adjacency.lean](Mathlibb/Adjacency.lean) | `num_containing_simplices_interior` | Needs hyperplane separation theory |
| [Sperner.lean](Mathlibb/Sperner.lean) | `non_panchromatic_has_two_almost_facets` | Partial; needs duplicate color argument |
| [Sperner.lean](Mathlibb/Sperner.lean) | `strong_sperner` (inductive step) | Needs handshaking parity argument |

## Proof Strategy

The proof follows the classical "door-counting" or "handshaking" argument:

1. **Base case (n=0)**: A 0-simplex has exactly 1 panchromatic face (itself)

2. **Inductive step**: 
   - Define incidences between n-simplices and their 0-almost-panchromatic (n-1)-facets
   - **Counting by facets**: Boundary facets appear in 1 simplex, interior facets in 2
   - **Counting by simplices**: Panchromatic simplices have 1 such facet, others have 0 or 2
   - **Parity**: |panchromatic| ≡ |boundary 0-almost facets| (mod 2)
   - **Induction**: Boundary facets biject with panchromatic faces of the lower-dimensional boundary complex

## Key Missing Mathlib Lemmas

To complete this formalization, we need:

1. **Affine independence through projections**: If a set is affinely independent in a hyperplane,
   its projection is affinely independent
   
2. **Triangulation purity**: In a triangulation of an n-simplex, every face extends to an n-face

3. **Relative interior theory**: Distinct simplices in a complex have disjoint relative interiors

4. **Half-space uniqueness**: Two simplices sharing a facet and extending to the same side must be equal

## References

- Sperner, E. (1928). "Neuer Beweis für die Invarianz der Dimensionszahl und des Gebietes"
- Su, F. E. (1999). "Rental Harmony: Sperner's Lemma in Fair Division"
