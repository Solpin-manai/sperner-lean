# Sperner's Lemma Formalization

A Lean 4 / Mathlib formalization of Sperner's lemma, a fundamental result in combinatorial topology.

**Status:** complete. `Geometry.Triangulation.sperner` is proved with no `sorry` and no added axiom; `python tools/check_complete.py` prints `COMPLETE` (it type-checks the statement in `tools/Statement.lean`, asks Lean for the axioms under the theorem, and scans `Mathlibb/` for `sorry` and `axiom`).

## How this proof was produced

The statement, the definitions and the base case come from Yaël Dillies and Bhavik Mehta's Lean 3 work and its Lean 4 statement in `YaelDillies/MiscYD` (their inductive step was left open; see mathlib4 issue #25231). Earlier attempts in this repository (2025-11 to 2026-05) did not finish it. The proof of the inductive step and of the geometry it needs (`Mathlibb/Triangulation.lean`, most of `Mathlibb/Sperner.lean`, `space_boundary` in `Mathlibb/Boundary.lean`) was written on 2026-12-02 by an AI model (Anthropic's Claude) working unattended, at the direction of the repository owner. No human has yet read the proof line by line. What stands behind the claim is Lean's kernel: `tools/check_complete.py` and the `complete` check on GitHub confirm that `Geometry.Triangulation.sperner`, as restated in `tools/Statement.lean`, depends on no `sorry` and on no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The route of the proof is described in `NEXT.md`.

## Project Structure

```
sperner-lean/
├── lakefile.toml            # Lake build configuration
├── lean-toolchain           # Pinned to leanprover/lean4:v4.27.0-rc1
├── Mathlibb.lean            # Root library file
├── Mathlibb/
│   ├── Triangulation.lean   # `Triangulation`; a facet lies in one top simplex on the boundary, in two inside
│   ├── Boundary.lean        # Boundary complex on a coordinate hyperplane; its space is the smaller simplex
│   └── Sperner.lean         # Door counting and the main theorem (`Triangulation.sperner`)
└── tools/
    ├── Statement.lean       # The claim, restated from scratch (the contract)
    └── check_complete.py    # Machine check: statement, axioms, no `sorry`
```

The four `.lean` files at the repository root (`Adjacency.lean`, `Adjacency_v2.lean`, `Boundary.lean`, `Sperner.lean`) are pre-refactor scratch versions kept for diff reference; they are **not** part of the library (`lakefile.toml` builds only `Mathlibb.*`) and still contain `sorry`.

## Building

```bash
lake exe cache get               # pulls pre-built Mathlib .oleans
lake build                       # builds the Mathlibb library
python tools/check_complete.py   # prints COMPLETE
```

Built and checked on `lean4:v4.27.0-rc1` / Mathlib `master @ c752ef944eba` (the rev pinned in `lake-manifest.json`).

## Main Result

### Sperner's Lemma (`Geometry.Triangulation.sperner`)

For any Sperner-colored triangulation of the standard n-simplex, the number of panchromatic
(rainbow) simplices is **odd** (and hence at least 1).

```lean
structure Triangulation (n : ℕ) where
  toComplex : SimplicialComplex ℝ (Fin (n + 1) → ℝ)
  space_eq : toComplex.space = stdSimplex ℝ (Fin (n + 1))
  faces_finite : toComplex.faces.Finite

def IsSpernerColoring (S : SimplicialComplex ℝ E) (c : E → Fin (m + 1)) : Prop :=
  ∀ ⦃x i⦄, x ∈ S.vertices → x i = 0 → c x ≠ i

def IsPanchromatic {α : Type*} (c : α → Fin (m + 1)) (X : Finset α) : Prop :=
  Set.SurjOn c X univ

theorem Triangulation.sperner {T : Triangulation m} {c : E → Fin (m + 1)}
    (hc : IsSpernerColoring T.toComplex c) :
    Odd {s ∈ T.toComplex.faces | IsPanchromatic c s}.ncard
```

Nothing is assumed about the triangulation beyond the three fields: that a facet lies in one top
simplex on the boundary and in two inside is proved, not a hypothesis.

## Proof

The classical door-counting argument, by induction on the dimension.

1. **Base case**: a triangulation of the 0-simplex is a single point (`zero_simplex_singleton`).

2. **Inductive step** (`sperner_step`). A *door* is a face with one vertex less than a top simplex,
   carrying exactly the nonzero colours. Count the pairs (top simplex, door inside it) in two ways.
   - **By simplices** (`card_doors_mod_two`): a panchromatic simplex has one door, any other none
     or two.
   - **By doors** (`Triangulation.boundary_one`, `Triangulation.interior_two`): a door on the
     boundary of the standard simplex lies in one top simplex, a door inside lies in two.
   - **Parity**: the number of panchromatic simplices has the parity of the number of boundary
     doors.
   - **Induction**: by the Sperner condition all boundary doors lie on the facet `x 0 = 0`
     (`door_onBoundary_iff`); there they are the panchromatic simplices of the boundary complex
     (`SimplicialComplex.boundary`, a triangulation by `space_boundary`) for the induced colouring
     `boundaryColoring` (`isPanchromatic_boundary_iff`).

### The geometry (`Mathlibb/Triangulation.lean`)

The standard simplex lies in the hyperplane `∑ x = 1`, which misses the origin. So the vertices of
a face are *linearly* independent, a top simplex is a basis of the ambient space, and the side of a
facet `t` on which a point lies is the sign of `φ` there, for a linear functional `φ` vanishing on
`t`. With that:

- `subset_of_bary_mem_convexHull`: a face containing the barycentre of `t` contains `t`.
- `exists_face_superset_near_bary`: near the barycentre of `t` the simplex is covered by the faces
  containing `t` (finitely many closed simplices; the only topology in the proof).
- `exists_container_pos`: on every side of `t` where the standard simplex has a point there is a
  top simplex containing `t`.
- `same_side_eq`: two top simplices containing `t` on the same side are equal (they would share a
  point off their common face).

## Contributing

This is personal research; there is no SLA on issues or PRs. If you spot something interesting, feel free to open an issue or PR — but expect responses on a best-effort basis.

## License

[Apache License 2.0](LICENSE). Some files derive from Mathlib (notably the original `Sperner.lean` skeleton credits Yaël Dillies and Bhavik Mehta); their original Apache 2.0 license is preserved in the file headers.

## References

- Sperner, E. (1928). "Neuer Beweis für die Invarianz der Dimensionszahl und des Gebietes." *Abh. Math. Sem. Univ. Hamburg* 6, 265–272.
- Su, F. E. (1999). "Rental Harmony: Sperner's Lemma in Fair Division." *Amer. Math. Monthly* 106, 930–942.
