# Next steps

The goal: `python tools/check_complete.py` prints `COMPLETE`. This file is the live plan; the
sections "Proof plan (S139)" and "State" are what a new round reads first.

## State (measured, not from prose)

See the tick marks in the plan below and `grep -n sorry Mathlibb/*.lean`. Updated at the end of
every round.

## Proof plan (S139)

Written 2026-12-02 (round 1). The route is the classical door-counting proof by induction on the
dimension, the one `Mathlibb/Sperner.lean` already sketched; what was missing was the geometry
(a facet lies in one top simplex on the boundary and in two inside) and true statements of the
auxiliary lemmas. Everything below follows from the three fields of `Triangulation` and nothing
else; no step needs a change to the main statement.

Notation: `E = Fin (n+1) → ℝ`, `K = T.toComplex`, `Δ = stdSimplex ℝ (Fin (n+1))`, `K.space = Δ`,
`K.faces` finite. A *top simplex* is a face with `n+1` vertices, a *facet* a face with `n`.

**The one idea that keeps the geometry short.** `Δ` lies in the affine hyperplane `∑ x = 1`,
which misses the origin. So a face (affinely independent, inside `Δ`) is *linearly* independent,
a top simplex is a *basis* of `E`, and "the side of the hyperplane through a facet `t`" is the sign
of `φ v` for a linear functional `φ` vanishing on `t`. No affine-span or orientation API is needed:
convex combinations are linear combinations and all side arguments are one-line computations
with `φ`.

### A. Faces are linear simplices (`Mathlibb/Triangulation.lean`)

- [ ] **A1 `mem_stdSimplex_of_mem_face`**: `s ∈ K.faces`, `x ∈ s` ⟹ `x ∈ Δ`.
  (`K.subset_space` + `space_eq`.)
- [ ] **A2 `linearIndependent_of_mem_faces`**: `s ∈ K.faces` ⟹ `LinearIndependent ℝ ((↑) : s → E)`.
  From `K.indep` and `∑ i, x i = 1` on `s`: if `∑ a_u • u = 0`, apply the coordinate sum to get
  `∑ a_u = 0`, then affine independence (`affineIndependent_iff`) gives `a = 0`.
- [ ] **A3 `card_le_of_mem_faces`**: `s ∈ K.faces` ⟹ `s.card ≤ n + 1`.
- [ ] **A4 `span_eq_top_of_card`**: `s ∈ K.faces`, `s.card = n + 1` ⟹ `span ℝ ↑s = ⊤`.
- [ ] **A5 `card_le_of_hyperplane`**: `s ∈ K.faces`, `∀ x ∈ s, x k = 0` ⟹ `s.card ≤ n`.
  (Already proved as `affineIndependent_on_hyperplane_card_le` in `Adjacency.lean`.)

### B. The barycentre of a face sees only the faces above it

`bary t := (t.card : ℝ)⁻¹ • ∑ u ∈ t, u`.

- [ ] **B1 `bary_mem_convexHull`**: `t` nonempty ⟹ `bary t ∈ convexHull ℝ ↑t`.
- [ ] **B2 `subset_of_bary_mem_convexHull`**: `t, s ∈ K.faces`, `bary t ∈ convexHull ℝ ↑s` ⟹
  `t ⊆ s`. Proof: `bary t ∈ convexHull ↑s ∩ convexHull ↑t ⊆ convexHull (↑s ∩ ↑t)`
  (`K.inter_subset_convexHull`); write it as a combination over `s ∩ t`, compare with the
  barycentre's own coefficients `1/card t > 0` by linear independence of `t` (A2): a vertex of `t`
  outside `s` would have coefficient `0`.
- [ ] **B3 `bary_pos`**: `t ∈ K.faces`, `¬ OnGeometricBoundary t` ⟹ `∀ k, 0 < bary t k`.
  (Each coordinate is `≥ 0` on `Δ` and `> 0` at some vertex of `t`.)

### C. Local covering (the only topology)

- [ ] **C1 `exists_face_superset_near_bary`**: `t ∈ K.faces`, `y ∈ Δ` ⟹
  `∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∃ s ∈ K.faces, t ⊆ s ∧ (1-δ) • bary t + δ • y ∈ convexHull ℝ ↑s`.
  Proof: `C := ⋃ {convexHull s | s ∈ K.faces, ¬ t ⊆ s}` is closed (finitely many faces, each hull
  compact: `Set.Finite.isCompact_convexHull`) and misses `bary t` (B2). `δ ↦ (1-δ)•bary t + δ•y`
  is continuous and is `bary t` at `0`, so for small `δ > 0` the point is outside `C`; it is in
  `Δ = K.space` by convexity, hence in some face, which must then contain `t`.

### D. One top simplex on each side (`Mathlibb/Triangulation.lean`)

Throughout `φ : E →ₗ[ℝ] ℝ` with `φ u = 0` for all `u ∈ t`.

- [ ] **D1 `exists_container_pos`** (a simplex exists on any side where `Δ` has room):
  `t ∈ K.faces`, `t.card = n`, `y ∈ Δ`, `0 < φ y` ⟹
  `∃ s ∈ K.faces, s.card = n+1 ∧ t ⊆ s ∧ ∀ v ∈ s, v ∉ t → 0 < φ v`.
  Proof: C1 gives `s ⊇ t` with `q := (1-δ)•bary t + δ•y ∈ convexHull s`; `φ q = δ φ y > 0` but
  `φ` vanishes on `convexHull t`, so `s ≠ t`, so `s.card = n+1` (A3) and `s = insert v t`;
  `φ q = w_v φ v` with `w_v ≥ 0` gives `φ v > 0`.
- [ ] **D2 `same_side_eq`** (replaces the old false-as-stated lemma, which used a coordinate):
  `s₁, s₂ ∈ K.faces`, both of card `n+1`, `t ⊆ s₁`, `t ⊆ s₂`, `t.card = n`, `v₁ ∈ s₁ \ t`,
  `v₂ ∈ s₂ \ t`, `0 < φ v₁`, `0 < φ v₂` ⟹ `s₁ = s₂`.
  Proof: suppose `v₁ ≠ v₂`. `s₂` is a basis (A4): `v₁ = ∑_{u∈t} a_u u + b v₂`; `φ v₁ = b φ v₂` so
  `b > 0`. With `L ≥ max |a_u|` the point `q := (v₁ + L ∑_{u∈t} u) / (1 + L n)` is a convex
  combination of `s₁` (weights `1` and `L`) and of `s₂` (weights `a_u + L ≥ 0` and `b`; the weights
  sum to `1 + L n` because the coordinate sum of every vertex is `1`). So
  `q ∈ convexHull (↑s₁ ∩ ↑s₂) = convexHull ↑t ⊆ ker φ`, but `φ q = φ v₁ / (1 + L n) > 0`.
- [ ] **D3 `boundary_one`**: `t ∈ K.faces`, `t.card = n`, `OnGeometricBoundary t` ⟹
  `(T.facetContainers t).ncard = 1`. With `φ = ` the `k`-th coordinate: existence by D1 at
  `y = e_k`; every container's extra vertex has `v k > 0` (`≥ 0` in `Δ`, `≠ 0` by A5); D2.
- [ ] **D4 `interior_two`**: `t ∈ K.faces`, `t.card = n`, `¬ OnGeometricBoundary t` ⟹
  `(T.facetContainers t).ncard = 2`. Take `φ ≠ 0` vanishing on `span t` (`span t ≠ ⊤` since
  `card t = n`; `Submodule.exists_le_ker_of_lt_top`). `0 = φ (bary t) = ∑_k (bary t)_k φ e_k` with
  all `(bary t)_k > 0` (B3) and some `φ e_k ≠ 0`, so there are `i, j` with `φ e_i > 0 > φ e_j`.
  D1 for `φ` and for `-φ` gives two different containers; any container's extra vertex has
  `φ v ≠ 0` (A4), so D2 for `φ` or `-φ` identifies it with one of the two.

`pure`, `at_most_two`, `interior_at_least_two` of the old file are not needed as separate lemmas
and are deleted with it (purity for facets is D1; general purity is never used).

### E. The boundary complex (`Mathlibb/Boundary.lean`)

- [ ] **E1 `space_boundary`**: true exactly as stated, without any extra hypothesis (the note above
  it was wrong). `⊇`: lift `v ∈ stdSimplex (Fin m)` to `x` with `x k = 0`; `x ∈ K.space`, so
  `x = ∑ w_u u` over a face `s`; the sub-face `{u ∈ s | 0 < w_u}` still has `x` in its hull, and all
  its vertices have `u k = 0` because `0 = x k = ∑ w_u (u k)` with `u k ≥ 0`. `⊆`: a face in the
  hyperplane has its hull in `Δ ∩ {x k = 0}`, whose projection is in the small simplex.
- [ ] **E2 `image_proj_injOn`**: `s ↦ s.image (proj k)` is injective on faces inside `{x k = 0}`.

### F. Counting (`Mathlibb/Sperner.lean`), dimension `m+1`, colours `Fin (m+2)`

A *door* is a face `t` with `t.card = m+1` and `IsAlmostPanchromatic c t 0`.

- [ ] **F1 `zero_simplex_singleton`**: true as stated (`stdSimplex ℝ (Fin 1)` is one point).
- [ ] **F2 `non_panchromatic_has_two_almost_facets`**: the open case (`w = u ∨ w = v`): otherwise
  `u, v ∈ s.erase w` share a colour, so `c` hits at most `m` colours there, not `m+1`.
- [ ] **F3 `card_of_panchromatic`**: a panchromatic face has `m+2` vertices (`≥` by surjectivity,
  `≤` by A3), so the set in the theorem is the set of panchromatic top simplices.
- [ ] **F4 `doors_of_top`**: for a top simplex `s`, the number of doors `t ⊆ s` is `1` if `s` is
  panchromatic and `0` or `2` otherwise (from the two facet lemmas; a door inside a face is a face).
- [ ] **F5 `boundary_door_iff`**: a door `t` with `OnGeometricBoundary t` lies on `x 0 = 0`
  (on `x k = 0`, `k ≠ 0`, colour `k` is forbidden by the Sperner condition but a door has it);
  conversely a face on `x 0 = 0` with all colours `≠ 0` present is a door (card by A5).
- [ ] **F6 `boundary_panchromatic_iff`**: with `c' y := pred (c (Fin.cons 0 y))` (an explicit
  colouring, no choice; replaces the `c'` of the old proof), for a face `t` on `x 0 = 0`:
  `IsPanchromatic c' (t.image (proj 0)) ↔ IsAlmostPanchromatic c t 0`; and `c'` is a Sperner
  colouring of `K.boundary 0`.
- [ ] **F7 `handshaking_parity`** restated for the real `c'` (the old one took an arbitrary `c'`
  and was false): `Odd #{boundary doors}` ⟹ `Odd #{panchromatic faces}`. Double count pairs
  (top simplex `s`, door `t ⊆ s`) with
  `Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow`; left side is
  `≡ #panchromatic` (F3, F4), right side `≡ #boundary doors` (D3, D4).
- [ ] **F8 `Triangulation.sperner`**: induction on `m`; base F1; step: `T.boundary 0` is a
  triangulation (E1, `boundary_finite`), `c'` is Sperner on it (F6), its panchromatic faces
  biject with the boundary doors (E2, F5, F6), then F7.

### Order

E1, F1, F2 (independent, easy) → A1–A5 → D2 → B1–B3 → C1 → D1 → D3, D4 → F3–F8.

## Contract changes

None. `tools/Statement.lean` has not been touched.

## Obstructions

None found. Every lemma in the plan is true from the three fields (checked on paper above).

## What the machine does (round 1 notes)

- `lakefile.toml` listed only three modules in `globs`, so `Mathlibb.Triangulation` was never
  built and `lake build Mathlibb.Sperner` failed before type-checking anything. Now
  `globs = ["Mathlibb.*"]`.
- `Mathlibb/Triangulation.lean` imported `Mathlib.LinearAlgebra.AffineSpace.AffineSubspace`, which
  does not exist at the pinned Mathlib (it is a directory now). The files `Triangulation`,
  `Adjacency`, `Sperner` had therefore never been type-checked against this pin.
- The first `lake build` that asked for `Mathlib.Topology.Algebra.Affine` compiled that one
  Mathlib module from source (77 s), although the pin had not moved (`lake-manifest.json` rev
  `c752ef9` = the checkout's HEAD, clean tree, 7516 sources and 7516 `.olean`s). One module, once;
  watched for more.
- Fast loop: `lake env lean Mathlibb/<File>.lean` type-checks one file without Lake's dependency
  pass; `lake build Mathlibb.<Module>` is needed only to produce the `.olean` the next file imports.

## Lessons kept from earlier rounds

- **Pin Mathlib; never `lake update`.** Between the Mathlib of lean 4.26 and 4.27 the
  `SimplicialComplex` structure changed shape (`down_closed` gained `t.Nonempty`, `vertices` became
  `{v | {v} ∈ faces}`, `inter_subset_convexHull` became a plain set inclusion, `Set.image_subset`
  was renamed `Set.image_mono`).
- **`IsLinearMap` instead of a bundled map** where a coercion mismatch appears:
  `(projLinear k).image_convexHull` produces `⇑(projLinear k)`, which does not unify with `proj k`;
  `IsLinearMap ℝ (proj k) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩` avoids it.
- **Root-level `.lean` copies are not built.** Work in `Mathlibb/`.
