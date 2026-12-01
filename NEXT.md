# Next steps

The goal: `python tools/check_complete.py` prints `COMPLETE`. This file is the live plan; the
sections "State" and "Proof plan (S139)" are what a new round reads first.

## State (measured 2026-12-02, round 1, commit `8206e0e`)

**`python tools/check_complete.py` prints `COMPLETE`** (run after a full `lake build`, exit 0):

```
COMPLETE: Geometry.Triangulation.sperner is proved; axioms within
['Classical.choice', 'Quot.sound', 'propext']; no sorry, no axiom in Mathlibb/.
```

Checked by hand as well, the same sitting:

- `grep -n sorry Mathlibb/*.lean`: no line. No `axiom`, `native_decide`, `unsafe`,
  `implemented_by`, `@[extern` either.
- `#print axioms Geometry.Triangulation.sperner`: `propext`, `Classical.choice`, `Quot.sound`.
- `#print Geometry.Triangulation`: the three fields `toComplex`, `space_eq`, `faces_finite`,
  unchanged. `IsSpernerColoring`, `IsPanchromatic` and the statement of `Triangulation.sperner`
  are character for character those of the starting commit `08ba869`.
- `git diff 08ba869 -- tools/ lean-toolchain lake-manifest.json`: empty.
- A full rebuild of the three modules prints no warning.

**What is left:** nothing mathematical. The branch `claude/s139-ispat` is local: not pushed, no
pull request (this round was told not to). A later round has nothing to prove; if it wants to
improve something, see "Possible clean-up" at the end.

## Proof plan (S139)

Written 2026-12-02 (round 1) before any proof, then carried out the same round. The route is the
classical door-counting proof by induction on the dimension. Everything follows from the three
fields of `Triangulation`; no step needed a change to the main statement.

Notation: `E = Fin (n+1) → ℝ`, `K = T.toComplex`, `Δ = stdSimplex ℝ (Fin (n+1))`, `K.space = Δ`,
`K.faces` finite. A *top simplex* is a face with `n+1` vertices, a *facet* a face with `n`.

**The one idea that keeps the geometry short.** `Δ` lies in the affine hyperplane `∑ x = 1`,
which misses the origin. So a face (affinely independent, inside `Δ`) is *linearly* independent,
a top simplex is a *basis* of `E`, and "the side of the hyperplane through a facet `t`" is the sign
of `φ v` for a linear functional `φ` vanishing on `t`. No affine-span or orientation API is needed:
convex combinations are linear combinations and all side arguments are one-line computations
with `φ`.

### A. Faces are linear simplices (`Mathlibb/Triangulation.lean`)

- [x] **A1 `mem_stdSimplex_of_mem_face`**: `s ∈ K.faces`, `x ∈ s` ⟹ `x ∈ Δ`.
- [x] **A2 `linearIndependent_of_mem_faces`**: `s ∈ K.faces` ⟹ `LinearIndependent ℝ ((↑) : s → E)`.
  Via the general `linearIndependent_of_affineIndependent_of_eq_one` (affinely independent points
  on `f = 1` are linearly independent) with `f = coordSum n`.
- [x] **A3 `card_le_of_mem_faces`**: `s ∈ K.faces` ⟹ `s.card ≤ n + 1`.
- [x] **A4 `span_eq_top_of_card`**: `s ∈ K.faces`, `s.card = n + 1` ⟹ `span ℝ ↑s = ⊤`; and
  `eq_zero_of_forall_mem_top`: a functional vanishing on a top simplex is `0`.
- [x] **A5 `card_le_of_hyperplane`**: `s ∈ K.faces`, `∀ x ∈ s, x k = 0` ⟹ `s.card ≤ n`
  (else the `k`-th coordinate functional would vanish on a basis).

### B. The barycentre of a face sees only the faces above it

`bary t := ∑ u ∈ t, (t.card : ℝ)⁻¹ • u`.

- [x] **B1 `bary_mem_convexHull`**, `bary_mem_stdSimplex`, `apply_bary_eq_zero`.
- [x] **B2 `subset_of_bary_mem_convexHull`**: `t, s ∈ K.faces`, `bary t ∈ convexHull ℝ ↑s` ⟹
  `t ⊆ s` (`K.inter_subset_convexHull`, then compare coefficients by A2).
- [x] **B3 `bary_pos`**: `t ∈ K.faces`, `¬ OnGeometricBoundary t` ⟹ `∀ k, 0 < bary t k`.

### C. Local covering (the only topology)

- [x] **C1 `exists_face_superset_near_bary`**: `t ∈ K.faces`, `y ∈ Δ` ⟹
  `∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∃ s ∈ K.faces, t ⊆ s ∧ (1-δ) • bary t + δ • y ∈ convexHull ℝ ↑s`.
  The union of the faces not containing `t` is closed (finitely many, each hull compact) and misses
  `bary t`; the segment towards `y` leaves it only after a positive time.

### D. One top simplex on each side (`Mathlibb/Triangulation.lean`)

Throughout `φ : E →ₗ[ℝ] ℝ` with `φ u = 0` for all `u ∈ t`.

- [x] **D1 `exists_container_pos`**: `t ∈ K.faces`, `t.card = n`, `y ∈ Δ`, `0 < φ y` ⟹
  `∃ s ∈ K.faces, s.card = n+1 ∧ t ⊆ s ∧ ∀ v ∈ s, v ∉ t → 0 < φ v`.
- [x] **D2 `same_side_eq`** (replaces the old lemma, which spoke of a coordinate):
  `s₁, s₂` top simplices containing `t`, `t.card = n`, `v₁ ∈ s₁ \ t`, `v₂ ∈ s₂ \ t`, `0 < φ v₁`,
  `0 < φ v₂` ⟹ `s₁ = s₂`. Write `v₁ = ∑ a_u u + b v₂` in the basis `s₂` (`b > 0`); with
  `L = ∑ |a_u|` the point `(v₁ + L ∑_{u∈t} u) / (1 + L n)` is a convex combination of both
  simplices and `φ` is positive there, but the hull of the common vertices is in `ker φ`.
- [x] **D3 `boundary_one`**: `OnGeometricBoundary t` ⟹ `(T.facetContainers t).ncard = 1`
  (`φ` = the `k`-th coordinate; D1 at `basisVec k`; A5; D2).
- [x] **D4 `interior_two`**: `¬ OnGeometricBoundary t` ⟹ `(T.facetContainers t).ncard = 2`
  (`φ ≠ 0` from `Submodule.exists_le_ker_of_lt_top`; `exists_basisVec_neg`: `φ` takes both signs
  on the vertices of `Δ` because `φ (bary t) = 0` with positive coordinates; D1 for `φ` and `-φ`;
  D2).

`pure`, `at_most_two`, `interior_at_least_two` of the old file were not needed and are gone.

### E. The boundary complex (`Mathlibb/Boundary.lean`)

- [x] **E1 `space_boundary`**: true exactly as stated; the note above it (asking for an extra
  hypothesis) was wrong. The sub-face of the vertices with positive weight lies in the hyperplane.
- [x] **E2 `image_proj_injOn`**: `s ↦ s.image (proj k)` is injective on sets inside `{x k = 0}`.

### F. Counting (`Mathlibb/Sperner.lean`), dimension `m+1`, colours `Fin (m+2)`

A *door* is a face `t` with `t.card = m+1` and `IsAlmostPanchromatic c t 0`.

- [x] **F1 `zero_simplex_singleton`**: true as stated.
- [x] **F2+F4 `card_doors_mod_two`** (new, for any finite set and colouring; replaces
  `panchromatic_has_unique_almost_facet` and `non_panchromatic_has_two_almost_facets`, whose old
  proofs did not compile): a simplex with `M+1` vertices has `1` door if panchromatic, `0` or `2`
  otherwise. Core: `not_isAlmostPanchromatic_erase` (`M` points cannot carry the `M` nonzero
  colours on a proper subset).
- [x] **F3 `card_of_isPanchromatic`**: a panchromatic face is a top simplex.
- [x] **F5 `door_onBoundary_iff`**: boundary doors are exactly the faces on `x 0 = 0` carrying all
  nonzero colours.
- [x] **F6 `boundaryColoring`**, `succ_boundaryColoring`, `isSpernerColoring_boundary`,
  `isPanchromatic_boundary_iff`: `c' y := pred (c (Fin.cons 0 y))`, explicit, no choice.
- [x] **F7 `sperner_step`** (replaces `handshaking_parity`, which took an arbitrary `c'` and was
  false as stated): odd number of panchromatic faces of the boundary for `boundaryColoring c` ⟹
  odd number of panchromatic faces. `Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow`
  plus `sum_mod_two_eq_card_filter`.
- [x] **F8 `Triangulation.sperner`**: induction on `m`; F1; F7 with E1.

## Contract changes

None. `tools/Statement.lean`, `tools/check_complete.py`, `lean-toolchain`, `lake-manifest.json`
are byte-identical to the starting commit.

## Obstructions

None. Every auxiliary statement that was false or unusable was replaced by a true one the main
proof uses (`same_side_eq`, `handshaking_parity` → `sperner_step`); the main theorem, the structure
and the two definitions are unchanged.

## What was learned (round 1)

- **Three of the four modules had never been type-checked against the pinned Mathlib.**
  `lakefile.toml` listed `Adjacency`, `Boundary`, `Sperner` but not `Triangulation`, and
  `Triangulation.lean` imported `Mathlib.LinearAlgebra.AffineSpace.AffineSubspace`, which is a
  directory at this pin. So "3 + 5 `sorry`s" was a count of text, not of a build: the old proofs in
  `Sperner.lean` had a dozen errors on top. `globs = ["Mathlibb.*"]` now builds every module.
- **`Mathlibb/Adjacency.lean` is deleted**: an unused re-export layer (duplicate definitions, two
  lemmas nothing used) that could not have compiled (it imported the broken `Triangulation`).
- **One Mathlib module was compiled from source once.** The first `lake build` that asked for
  `Mathlib.Topology.Algebra.Affine` rebuilt that single module (77 s), although the pin had not
  moved (`lake-manifest.json` rev `c752ef9` = the checkout's HEAD, clean tree, 7516 sources and
  7516 `.olean`s before and after). The rule for this effort says to stop when Mathlib compiles
  from source because the pin moved; the pin was verified unmoved, it was one module, and no later
  build compiled anything else from Mathlib, so the round went on. Not investigated: why that one
  module's cache entry was rejected.
- **Fast loop**: `lake env lean Mathlibb/<File>.lean` (20–60 s, no `.olean`), then
  `lake build Mathlibb.<Module>` once the file is clean.
- **Mathlib names that were needed** (at this pin): `Finset.mem_convexHull'` (weights without
  `centerMass`), `affineIndependent_iff`, `LinearIndependent.span_eq_top_of_card_eq_finrank'`,
  `LinearIndependent.fintype_card_le_finrank`, `Submodule.mem_span_finset`,
  `Submodule.exists_le_ker_of_lt_top` (in `Mathlib.LinearAlgebra.Basis.VectorSpace`),
  `finrank_span_finset_le_card`, `LinearMap.pi_apply_eq_sum_univ`,
  `Set.Finite.isClosed_biUnion`, `Set.Finite.isClosed_convexHull`
  (`Mathlib.Analysis.Convex.Topology`), `Ioc_mem_nhdsGT`, `Finset.card_le_card_of_surjOn`,
  `Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow` (takes the relation explicitly),
  `Set.ncard_image_of_injOn`, `Set.ncard_eq_two`, `stdSimplex_unique`,
  `Finset.card_insert_of_notMem` / `Finset.notMem_erase` (the `notMem` spelling).
- **Prior art looked at**: Mathlib's `SimplicialComplex/Basic.lean` at the pin (read in full; it
  has no purity or facet-counting lemma). A GitHub repository search for Lean Sperner projects
  returned only this repository and unrelated ones (Sperner's *theorem* on antichains, EFX);
  the Lean 3 `sperner-again` branch was not read.
- **Shell trap on this machine**: a long `bash` here-document containing Lean text failed to parse
  twice ("unexpected EOF"); writing the script to a file first works.

## Possible clean-up (none of it is needed for `COMPLETE`)

- The root-level `Adjacency.lean`, `Adjacency_v2.lean`, `Boundary.lean`, `Sperner.lean` and the
  three `*.py` helper scripts are pre-refactor scratch, not built, and still contain `sorry`.
  Deleting them is the owner's call (`CLAUDE.md`).
- `Triangulation.topSimplices` is defined and unused.
- `Mathlibb` is a private namespace name; an upstream contribution would move
  `Triangulation.lean`'s geometry next to `Mathlib/Analysis/Convex/SimplicialComplex/Basic.lean`.

## Lessons kept from earlier rounds

- **Pin Mathlib; never `lake update`.** Between the Mathlib of lean 4.26 and 4.27 the
  `SimplicialComplex` structure changed shape (`down_closed` gained `t.Nonempty`, `vertices` became
  `{v | {v} ∈ faces}`, `inter_subset_convexHull` became a plain set inclusion, `Set.image_subset`
  was renamed `Set.image_mono`).
- **`IsLinearMap` instead of a bundled map** where a coercion mismatch appears:
  `(projLinear k).image_convexHull` produces `⇑(projLinear k)`, which does not unify with `proj k`;
  `IsLinearMap ℝ (proj k) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩` avoids it.
- **Root-level `.lean` copies are not built.** Work in `Mathlibb/`.
