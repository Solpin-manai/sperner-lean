/-
Copyright (c) 2025 Sol Manai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sol Manai
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Triangulations of the Standard Simplex

This file defines the notion of a triangulation of the n-dimensional standard simplex
and establishes its key properties for use in Sperner's lemma.

## Main definitions

* `Triangulation n`: A simplicial complex that triangulates the n-dimensional standard simplex
* `Triangulation.topSimplices`: The set of top-dimensional (n-dimensional) simplices
* `Triangulation.facetContainers`: The set of top simplices containing a given codim-1 face
* `Triangulation.OnGeometricBoundary`: A face lies on a coordinate hyperplane
* `Triangulation.bary`: The barycentre of a finite set of points

## Main results

* `Triangulation.linearIndependent_of_mem_faces`: the vertices of a face are linearly independent
* `Triangulation.exists_container_pos`: a facet has a top simplex on every side of its hyperplane
  on which the standard simplex has a point
* `Triangulation.same_side_eq`: two top simplices sharing a facet on the same side are equal
* `Triangulation.boundary_one`: A boundary facet is contained in exactly 1 top simplex
* `Triangulation.interior_two`: An interior facet is contained in exactly 2 top simplices

## Implementation notes

A triangulation is defined as a structure bundling a simplicial complex with the property
that its space equals the standard simplex.

The standard simplex lies in the affine hyperplane `∑ i, x i = 1`, which misses the origin. Hence
the vertices of a face, being affinely independent, are *linearly* independent, a top simplex is a
basis of the ambient space, and the side of a facet `t` on which a point lies is the sign of `φ` at
that point, for a linear functional `φ` vanishing on `t`. All the geometry below is phrased with
such a `φ`.

## References

* [Sperner, E. "Neuer Beweis für die Invarianz der Dimensionszahl und des Gebietes"]
-/

open Set Finset

namespace Geometry

variable {n : ℕ}

/-- A triangulation of the n-dimensional standard simplex is a simplicial complex
    whose space equals the standard simplex. -/
structure Triangulation (n : ℕ) where
  /-- The underlying simplicial complex. -/
  toComplex : SimplicialComplex ℝ (Fin (n + 1) → ℝ)
  /-- The complex covers exactly the standard simplex. -/
  space_eq : toComplex.space = stdSimplex ℝ (Fin (n + 1))
  /-- The set of faces is finite. -/
  faces_finite : toComplex.faces.Finite

/-! ### General lemmas -/

/-- The sum of the coordinates, as a linear functional. -/
def coordSum (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum]

@[simp] theorem coordSum_apply (x : Fin (n + 1) → ℝ) : coordSum n x = ∑ i, x i := rfl

/-- The `i`-th vertex of the standard simplex. -/
def basisVec (i : Fin (n + 1)) : Fin (n + 1) → ℝ := fun j => if i = j then 1 else 0

theorem basisVec_mem_stdSimplex (i : Fin (n + 1)) : basisVec i ∈ stdSimplex ℝ (Fin (n + 1)) :=
  ite_eq_mem_stdSimplex ℝ i

/-- A linear functional on `ℝ^(n+1)` is determined by its values at the vertices of the simplex. -/
theorem apply_eq_sum_basisVec (φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (x : Fin (n + 1) → ℝ) :
    φ x = ∑ i, x i * φ (basisVec i) :=
  LinearMap.pi_apply_eq_sum_univ φ x

/-- Affinely independent points on an affine hyperplane `f = 1`, which misses the origin, are
linearly independent. -/
theorem linearIndependent_of_affineIndependent_of_eq_one {ι V : Type*} [AddCommGroup V]
    [Module ℝ V] {p : ι → V} (hp : AffineIndependent ℝ p) (f : V →ₗ[ℝ] ℝ)
    (hf : ∀ i, f (p i) = 1) : LinearIndependent ℝ p := by
  rw [linearIndependent_iff']
  intro s w hw i hi
  have hsum : ∑ e ∈ s, w e = 0 := by
    have h := congrArg f hw
    rw [map_sum, map_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun e _ => by rw [map_smul, hf, smul_eq_mul, mul_one]
  exact affineIndependent_iff.1 hp s w hsum hw i hi

/-- A convex combination of `v` and the points of `t`, written with the weight of `v` apart. -/
theorem smul_add_sum_mem_convexHull_insert {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DecidableEq V] {v : V} {t : Finset V} (hv : v ∉ t) {α : ℝ} {β : V → ℝ} (hα : 0 ≤ α)
    (hβ : ∀ u ∈ t, 0 ≤ β u) (hsum : α + ∑ u ∈ t, β u = 1) :
    α • v + ∑ u ∈ t, β u • u ∈ convexHull ℝ (↑(insert v t) : Set V) := by
  have hne : ∀ u ∈ t, u ≠ v := fun u hu h => hv (h ▸ hu)
  refine Finset.mem_convexHull'.2 ⟨fun u => if u = v then α else β u, ?_, ?_, ?_⟩
  · intro u hu
    show 0 ≤ (if u = v then α else β u)
    by_cases h : u = v
    · rw [if_pos h]; exact hα
    · rw [if_neg h]; exact hβ u ((Finset.mem_insert.1 hu).resolve_left h)
  · rw [Finset.sum_insert hv, if_pos rfl, ← hsum]
    congr 1
    exact Finset.sum_congr rfl fun u hu => if_neg (hne u hu)
  · rw [Finset.sum_insert hv]
    beta_reduce
    rw [if_pos rfl]
    congr 1
    exact Finset.sum_congr rfl fun u hu => by rw [if_neg (hne u hu)]

/-- A set with one more element than a subset `t` is `t` with that element inserted. -/
theorem eq_insert_of_subset_of_card {α : Type*} [DecidableEq α] {s t : Finset α} {v : α}
    (hts : t ⊆ s) (hv : v ∈ s) (hvt : v ∉ t) (hcard : s.card = t.card + 1) : s = insert v t :=
  (Finset.eq_of_subset_of_card_le (Finset.insert_subset hv hts)
    (le_of_eq (by rw [Finset.card_insert_of_notMem hvt, hcard]))).symm

namespace Triangulation

variable (T : Triangulation n)

/-- A face lies on the geometric boundary of the standard simplex if all its vertices
    have some common coordinate equal to zero. -/
def OnGeometricBoundary (t : Finset (Fin (n + 1) → ℝ)) : Prop :=
  ∃ k : Fin (n + 1), ∀ x ∈ t, x k = 0

/-- The set of top-dimensional simplices (those with n+1 vertices). -/
def topSimplices : Set (Finset (Fin (n + 1) → ℝ)) :=
  {s ∈ T.toComplex.faces | s.card = n + 1}

/-- The set of top-dimensional simplices containing a given face. -/
def facetContainers (t : Finset (Fin (n + 1) → ℝ)) : Set (Finset (Fin (n + 1) → ℝ)) :=
  {s ∈ T.toComplex.faces | s.card = n + 1 ∧ t ⊂ s}

/-- The barycentre of a finite set of points. -/
noncomputable def bary (t : Finset (Fin (n + 1) → ℝ)) : Fin (n + 1) → ℝ :=
  ∑ u ∈ t, (t.card : ℝ)⁻¹ • u

/-! ### Faces are linear simplices -/

variable {T}
variable {s t : Finset (Fin (n + 1) → ℝ)}

/-- The vertices of a face lie in the standard simplex. -/
theorem mem_stdSimplex_of_mem_face (hs : s ∈ T.toComplex.faces) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ s) : x ∈ stdSimplex ℝ (Fin (n + 1)) :=
  T.space_eq ▸ T.toComplex.subset_space hs (Finset.mem_coe.2 hx)

/-- The convex hull of a face lies in the standard simplex. -/
theorem convexHull_subset_stdSimplex (hs : s ∈ T.toComplex.faces) :
    convexHull ℝ (↑s : Set (Fin (n + 1) → ℝ)) ⊆ stdSimplex ℝ (Fin (n + 1)) :=
  T.space_eq ▸ SimplicialComplex.convexHull_subset_space hs

/-- The coordinates of a vertex of a face sum to one. -/
theorem coordSum_eq_one (hs : s ∈ T.toComplex.faces) {x : Fin (n + 1) → ℝ} (hx : x ∈ s) :
    coordSum n x = 1 :=
  (mem_stdSimplex_of_mem_face hs hx).2

/-- The vertices of a face are linearly independent (not only affinely): the standard simplex
lies in a hyperplane missing the origin. -/
theorem linearIndependent_of_mem_faces (hs : s ∈ T.toComplex.faces) :
    LinearIndependent ℝ ((↑) : s → Fin (n + 1) → ℝ) :=
  linearIndependent_of_affineIndependent_of_eq_one (T.toComplex.indep hs) (coordSum n)
    fun i => coordSum_eq_one hs i.2

/-- A vanishing linear combination of the vertices of a face has zero coefficients. -/
theorem eq_zero_of_sum_smul_eq_zero (hs : s ∈ T.toComplex.faces) (g : (Fin (n + 1) → ℝ) → ℝ)
    (h : ∑ u ∈ s, g u • u = 0) : ∀ u ∈ s, g u = 0 := by
  intro u hu
  have hli := linearIndependent_of_mem_faces hs
  exact Fintype.linearIndependent_iff.1 hli (fun i => g i)
    ((Finset.sum_coe_sort s fun u => g u • u).trans h) ⟨u, hu⟩

/-- A face has at most `n + 1` vertices. -/
theorem card_le_of_mem_faces (hs : s ∈ T.toComplex.faces) : s.card ≤ n + 1 := by
  have h := (linearIndependent_of_mem_faces hs).fintype_card_le_finrank
  simpa using h

/-- A top simplex spans the ambient space. -/
theorem span_eq_top_of_card (hs : s ∈ T.toComplex.faces) (hcard : s.card = n + 1) :
    Submodule.span ℝ (↑s : Set (Fin (n + 1) → ℝ)) = ⊤ := by
  have h := (linearIndependent_of_mem_faces hs).span_eq_top_of_card_eq_finrank'
    (by simp [hcard])
  simpa using h

/-- A linear functional vanishing on a top simplex vanishes. -/
theorem eq_zero_of_forall_mem_top (hs : s ∈ T.toComplex.faces) (hcard : s.card = n + 1)
    (φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ u ∈ s, φ u = 0) : φ = 0 := by
  rw [← LinearMap.ker_eq_top, ← top_le_iff, ← span_eq_top_of_card hs hcard, Submodule.span_le]
  exact fun u hu => LinearMap.mem_ker.2 (hφ u (Finset.mem_coe.1 hu))

/-- A face inside a coordinate hyperplane has at most `n` vertices. -/
theorem card_le_of_hyperplane (hs : s ∈ T.toComplex.faces) {k : Fin (n + 1)}
    (hk : ∀ x ∈ s, x k = 0) : s.card ≤ n := by
  have h1 := card_le_of_mem_faces hs
  by_contra hlt
  have hcard : s.card = n + 1 := by omega
  have h0 := eq_zero_of_forall_mem_top hs hcard
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) k) hk
  have h2 := congrArg (fun f : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ => f (Pi.single k 1)) h0
  simp at h2

/-! ### The barycentre of a face sees only the faces above it -/

theorem bary_mem_convexHull (ht : t.Nonempty) :
    bary t ∈ convexHull ℝ (↑t : Set (Fin (n + 1) → ℝ)) := by
  refine Finset.mem_convexHull'.2 ⟨fun _ => (t.card : ℝ)⁻¹, fun _ _ => by positivity, ?_, rfl⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀]
  exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ht)

theorem bary_mem_stdSimplex (ht : t ∈ T.toComplex.faces) :
    bary t ∈ stdSimplex ℝ (Fin (n + 1)) :=
  convexHull_subset_stdSimplex ht
    (bary_mem_convexHull (SimplicialComplex.nonempty_of_mem_faces ht))

/-- A linear functional vanishing on `t` vanishes at its barycentre. -/
theorem apply_bary_eq_zero (φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ u ∈ t, φ u = 0) :
    φ (bary t) = 0 := by
  rw [bary, map_sum]
  exact Finset.sum_eq_zero fun u hu => by rw [map_smul, hφ u hu, smul_zero]

/-- If the barycentre of the face `t` lies in the face `s`, then `t ⊆ s`. -/
theorem subset_of_bary_mem_convexHull (ht : t ∈ T.toComplex.faces) (hs : s ∈ T.toComplex.faces)
    (h : bary t ∈ convexHull ℝ (↑s : Set (Fin (n + 1) → ℝ))) : t ⊆ s := by
  classical
  have ht_ne := SimplicialComplex.nonempty_of_mem_faces ht
  have hmem := T.toComplex.inter_subset_convexHull hs ht ⟨h, bary_mem_convexHull ht_ne⟩
  rw [← Finset.coe_inter] at hmem
  obtain ⟨w, -, -, hwx⟩ := Finset.mem_convexHull'.1 hmem
  have h1 : ∑ u ∈ t, (if u ∈ s then w u else 0) • u = ∑ u ∈ s ∩ t, w u • u := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> simp
  have hsum : ∑ u ∈ t, ((if u ∈ s then w u else 0) - (t.card : ℝ)⁻¹) • u = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [h1, hwx]
    exact sub_self _
  intro u hu
  by_contra hus
  have h0 := eq_zero_of_sum_smul_eq_zero ht _ hsum u hu
  rw [if_neg hus, zero_sub, neg_eq_zero, inv_eq_zero] at h0
  exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ht_ne) h0

/-- The barycentre of a face that is not on the boundary has positive coordinates. -/
theorem bary_pos (ht : t ∈ T.toComplex.faces) (hint : ¬OnGeometricBoundary t)
    (k : Fin (n + 1)) : 0 < bary t k := by
  unfold OnGeometricBoundary at hint
  push_neg at hint
  obtain ⟨x, hx, hxk⟩ := hint k
  have hb : bary t k = ∑ u ∈ t, (t.card : ℝ)⁻¹ * u k := by
    simp [bary, Finset.sum_apply]
  rw [hb]
  have hcard : (0 : ℝ) < (t.card : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨x, hx⟩))
  exact Finset.sum_pos' (fun u hu => mul_nonneg hcard.le ((mem_stdSimplex_of_mem_face ht hu).1 k))
    ⟨x, hx, mul_pos hcard (lt_of_le_of_ne ((mem_stdSimplex_of_mem_face ht hx).1 k) (Ne.symm hxk))⟩

/-! ### Local covering -/

/-- Moving a little from the barycentre of a face `t` towards any point of the simplex, one stays
inside a face containing `t`. This is the only place where topology (finiteness of the complex,
closedness of the simplices) enters. -/
theorem exists_face_superset_near_bary (ht : t ∈ T.toComplex.faces) {y : Fin (n + 1) → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin (n + 1))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ s ∈ T.toComplex.faces, t ⊆ s ∧
      (1 - δ) • bary t + δ • y ∈ convexHull ℝ (↑s : Set (Fin (n + 1) → ℝ)) := by
  classical
  -- the union of the faces that do not contain `t` is closed and misses the barycentre
  set C : Set (Fin (n + 1) → ℝ) :=
    ⋃ s ∈ {s | s ∈ T.toComplex.faces ∧ ¬t ⊆ s}, convexHull ℝ (↑s : Set (Fin (n + 1) → ℝ))
    with hC
  have hCclosed : IsClosed C :=
    Set.Finite.isClosed_biUnion (T.faces_finite.subset fun s hs => hs.1)
      fun s _ => s.finite_toSet.isClosed_convexHull
  have hbary : bary t ∉ C := by
    intro h
    obtain ⟨s, ⟨hs, hts⟩, hmem⟩ := Set.mem_iUnion₂.1 h
    exact hts (subset_of_bary_mem_convexHull ht hs hmem)
  let f : ℝ → Fin (n + 1) → ℝ := fun δ => (1 - δ) • bary t + δ • y
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 ∈ Cᶜ := by
    have : f 0 = bary t := by simp [f]
    rw [this]
    exact hbary
  have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), f δ ∈ Cᶜ :=
    ((hf.tendsto 0).eventually (hCclosed.isOpen_compl.eventually_mem hf0)).filter_mono
      nhdsWithin_le_nhds
  have hIoc : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ ∈ Set.Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT one_pos
  obtain ⟨δ, hδC, hδ⟩ := (hev.and hIoc).exists
  refine ⟨δ, hδ.1, hδ.2, ?_⟩
  have hmemΔ : f δ ∈ stdSimplex ℝ (Fin (n + 1)) :=
    convex_stdSimplex ℝ _ (bary_mem_stdSimplex ht) hy (by linarith [hδ.2]) hδ.1.le (by ring)
  rw [← T.space_eq] at hmemΔ
  obtain ⟨s, hs, hfs⟩ := SimplicialComplex.mem_space_iff.1 hmemΔ
  refine ⟨s, hs, ?_, hfs⟩
  by_contra hts
  exact hδC (Set.mem_iUnion₂.2 ⟨s, ⟨hs, hts⟩, hfs⟩)

/-! ### One top simplex on each side of a facet

Throughout, `φ` is a linear functional vanishing on the facet `t`; the side of a point is the sign
of `φ` there. -/

/-- **A simplex exists on every side where the standard simplex has room.** If `φ` vanishes on the
facet `t` and is positive somewhere on the standard simplex, then `t` lies in a top simplex whose
remaining vertex is on the positive side. -/
theorem exists_container_pos (ht : t ∈ T.toComplex.faces) (hcard : t.card = n)
    (φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ u ∈ t, φ u = 0) {y : Fin (n + 1) → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin (n + 1))) (hφy : 0 < φ y) :
    ∃ s ∈ T.toComplex.faces, s.card = n + 1 ∧ t ⊆ s ∧ ∀ v ∈ s, v ∉ t → 0 < φ v := by
  classical
  obtain ⟨δ, hδ0, -, s, hs, hts, hq⟩ := exists_face_superset_near_bary ht hy
  have hφq : 0 < φ ((1 - δ) • bary t + δ • y) := by
    rw [map_add, map_smul, map_smul, apply_bary_eq_zero φ hφ, smul_zero, zero_add, smul_eq_mul]
    exact mul_pos hδ0 hφy
  obtain ⟨w, hw0, -, hwx⟩ := Finset.mem_convexHull'.1 hq
  rw [← hwx, map_sum] at hφq
  -- some vertex of `s` contributes positively
  obtain ⟨v, hv, hvpos⟩ : ∃ v ∈ s, 0 < φ (w v • v) := by
    by_contra h
    push_neg at h
    exact absurd (Finset.sum_nonpos h) (not_le.2 hφq)
  rw [map_smul, smul_eq_mul] at hvpos
  have hvt : v ∉ t := fun hvt => by
    rw [hφ v hvt, mul_zero] at hvpos
    exact lt_irrefl _ hvpos
  have hφv : 0 < φ v := by
    by_contra h
    nlinarith [hw0 v hv, not_lt.1 h]
  have hcs : s.card = n + 1 := by
    have h1 := Finset.card_le_card (Finset.insert_subset hv hts)
    rw [Finset.card_insert_of_notMem hvt, hcard] at h1
    have h2 := card_le_of_mem_faces hs
    omega
  have hseq : s = insert v t := eq_insert_of_subset_of_card hts hv hvt (by rw [hcs, hcard])
  refine ⟨s, hs, hcs, hts, fun v' hv' hv't => ?_⟩
  rw [hseq, Finset.mem_insert] at hv'
  rcases hv' with rfl | h
  · exact hφv
  · exact absurd h hv't

/-- **Two top simplices sharing a facet on the same side are equal.** The side is measured by a
linear functional `φ` vanishing on the facet. -/
theorem same_side_eq {s₁ s₂ : Finset (Fin (n + 1) → ℝ)} (hs₁ : s₁ ∈ T.toComplex.faces)
    (hs₂ : s₂ ∈ T.toComplex.faces) (hc₁ : s₁.card = n + 1) (hc₂ : s₂.card = n + 1)
    (ht₁ : t ⊆ s₁) (ht₂ : t ⊆ s₂) (hcard : t.card = n)
    (φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ u ∈ t, φ u = 0)
    {v₁ v₂ : Fin (n + 1) → ℝ} (hv₁ : v₁ ∈ s₁) (hv₁t : v₁ ∉ t) (hv₂ : v₂ ∈ s₂) (hv₂t : v₂ ∉ t)
    (hφ₁ : 0 < φ v₁) (hφ₂ : 0 < φ v₂) : s₁ = s₂ := by
  classical
  have hs₁eq : s₁ = insert v₁ t := eq_insert_of_subset_of_card ht₁ hv₁ hv₁t (by rw [hc₁, hcard])
  have hs₂eq : s₂ = insert v₂ t := eq_insert_of_subset_of_card ht₂ hv₂ hv₂t (by rw [hc₂, hcard])
  suffices h : v₁ = v₂ by rw [hs₁eq, hs₂eq, h]
  by_contra hne
  -- write `v₁` in the basis `s₂`
  have hv₁span : v₁ ∈ Submodule.span ℝ (↑s₂ : Set (Fin (n + 1) → ℝ)) := by
    rw [span_eq_top_of_card hs₂ hc₂]
    exact Submodule.mem_top
  obtain ⟨a, -, ha⟩ := Submodule.mem_span_finset.1 hv₁span
  rw [hs₂eq, Finset.sum_insert hv₂t] at ha
  set b := a v₂ with hb
  -- the coefficient of `v₂` is positive
  have hφsum : ∑ u ∈ t, φ (a u • u) = 0 :=
    Finset.sum_eq_zero fun u hu => by rw [map_smul, hφ u hu, smul_zero]
  have hbφ : b * φ v₂ = φ v₁ := by
    have h := congrArg φ ha
    rw [map_add, map_smul, map_sum, hφsum, add_zero, smul_eq_mul] at h
    exact h
  have hbpos : 0 < b := by
    by_contra h
    nlinarith [not_lt.1 h]
  -- the coefficients sum to one
  have hcoef : b + ∑ u ∈ t, a u = 1 := by
    have h := congrArg (coordSum n) ha
    rw [map_add, map_smul, map_sum, coordSum_eq_one hs₂ hv₂, coordSum_eq_one hs₁ hv₁,
      smul_eq_mul, mul_one] at h
    rw [← h]
    congr 1
    exact Finset.sum_congr rfl fun u hu => by
      rw [map_smul, coordSum_eq_one hs₂ (ht₂ hu), smul_eq_mul, mul_one]
  -- a common point of the two simplices off the facet
  set L : ℝ := ∑ u ∈ t, |a u| with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun u _ => abs_nonneg _
  have haL : ∀ u ∈ t, 0 ≤ a u + L := fun u hu => by
    have h1 : |a u| ≤ L := Finset.single_le_sum (f := fun u => |a u|) (fun u _ => abs_nonneg _) hu
    have h2 := neg_abs_le (a u)
    linarith
  set D : ℝ := 1 + L * n with hD
  have hDpos : 0 < D := by positivity
  have hmem₁ : D⁻¹ • v₁ + ∑ u ∈ t, (D⁻¹ * L) • u ∈
      convexHull ℝ (↑s₁ : Set (Fin (n + 1) → ℝ)) := by
    rw [hs₁eq]
    refine smul_add_sum_mem_convexHull_insert hv₁t (inv_pos.2 hDpos).le
      (fun u _ => mul_nonneg (inv_pos.2 hDpos).le hL0) ?_
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have : D⁻¹ + (n : ℝ) * (D⁻¹ * L) = D⁻¹ * D := by rw [hD]; ring
    rw [this, inv_mul_cancel₀ hDpos.ne']
  have hmem₂ : (D⁻¹ * b) • v₂ + ∑ u ∈ t, (D⁻¹ * (a u + L)) • u ∈
      convexHull ℝ (↑s₂ : Set (Fin (n + 1) → ℝ)) := by
    rw [hs₂eq]
    refine smul_add_sum_mem_convexHull_insert hv₂t (mul_nonneg (inv_pos.2 hDpos).le hbpos.le)
      (fun u hu => mul_nonneg (inv_pos.2 hDpos).le (haL u hu)) ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
      ← mul_add]
    have : b + (∑ u ∈ t, a u + (n : ℝ) * L) = D := by rw [hD]; linarith
    rw [this, inv_mul_cancel₀ hDpos.ne']
  have heq : (D⁻¹ * b) • v₂ + ∑ u ∈ t, (D⁻¹ * (a u + L)) • u =
      D⁻¹ • v₁ + ∑ u ∈ t, (D⁻¹ * L) • u := by
    rw [← ha]
    simp only [mul_add, add_smul, Finset.sum_add_distrib, mul_smul, smul_add, Finset.smul_sum]
    abel
  rw [heq] at hmem₂
  -- it lies in the hull of the common vertices, where `φ` vanishes
  have hker : convexHull ℝ ((↑s₁ : Set (Fin (n + 1) → ℝ)) ∩ ↑s₂) ⊆ ↑(LinearMap.ker φ) := by
    refine convexHull_min ?_ (LinearMap.ker φ).convex
    rintro x ⟨hx₁, hx₂⟩
    rw [hs₁eq] at hx₁
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx₁) with rfl | hxt
    · rw [hs₂eq] at hx₂
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx₂) with h | h
      · exact absurd h hne
      · exact absurd h hv₁t
    · exact LinearMap.mem_ker.2 (hφ x hxt)
  have hzero : φ (D⁻¹ • v₁ + ∑ u ∈ t, (D⁻¹ * L) • u) = 0 :=
    LinearMap.mem_ker.1 (hker (T.toComplex.inter_subset_convexHull hs₁ hs₂ ⟨hmem₁, hmem₂⟩))
  rw [map_add, map_smul, map_sum,
    Finset.sum_eq_zero (fun u hu => by rw [map_smul, hφ u hu, smul_zero]), add_zero,
    smul_eq_mul] at hzero
  exact absurd hzero (mul_pos (inv_pos.2 hDpos) hφ₁).ne'

/-- If `φ` vanishes on a non-boundary face and is positive at some vertex of the standard simplex,
it is negative at another one. -/
theorem exists_basisVec_neg (ht : t ∈ T.toComplex.faces) (hint : ¬OnGeometricBoundary t)
    (φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ u ∈ t, φ u = 0) {i : Fin (n + 1)}
    (hi : 0 < φ (basisVec i)) : ∃ j, φ (basisVec j) < 0 := by
  by_contra h
  push_neg at h
  have h0 : ∑ k, bary t k * φ (basisVec k) = 0 := by
    rw [← apply_eq_sum_basisVec, apply_bary_eq_zero φ hφ]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_nonneg (bary_pos ht hint k).le (h k))).1 h0 i (Finset.mem_univ i)
  exact absurd h1 (mul_pos (bary_pos ht hint i) hi).ne'

/-! ### Counting the top simplices around a facet -/

variable (T)

/-- A boundary facet is contained in exactly 1 top-dimensional simplex. -/
theorem boundary_one
    (t : Finset (Fin (n + 1) → ℝ))
    (ht : t ∈ T.toComplex.faces)
    (ht_card : t.card = n)
    (ht_bdy : OnGeometricBoundary t) :
    (T.facetContainers t).ncard = 1 := by
  classical
  obtain ⟨k, hk⟩ := ht_bdy
  set φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k with hφdef
  have hφ : ∀ u ∈ t, φ u = 0 := hk
  -- every top simplex above `t` has its remaining vertex on the positive side
  have hpos : ∀ s ∈ T.toComplex.faces, s.card = n + 1 → t ⊆ s → ∀ v ∈ s, v ∉ t → 0 < φ v := by
    intro s hs hsc hts v hv hvt
    have hv0 : 0 ≤ v k := (mem_stdSimplex_of_mem_face hs hv).1 k
    refine lt_of_le_of_ne hv0 fun hvk => ?_
    have hseq : s = insert v t := eq_insert_of_subset_of_card hts hv hvt (by rw [hsc, ht_card])
    have hall : ∀ x ∈ s, x k = 0 := by
      intro x hx
      rw [hseq, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hvk.symm
      · exact hk x hx
    have := card_le_of_hyperplane hs hall
    omega
  obtain ⟨s, hs, hsc, hts, -⟩ := exists_container_pos ht ht_card φ hφ
    (basisVec_mem_stdSimplex k) (by simp [hφdef, basisVec])
  have hss : t ⊂ s := ⟨hts, fun hst => by have := Finset.card_le_card hst; omega⟩
  obtain ⟨v, hv, hvt⟩ := Finset.exists_of_ssubset hss
  rw [Set.ncard_eq_one]
  refine ⟨s, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hs, hsc, hss⟩, ?_⟩⟩
  rintro s' ⟨hs', hs'c, hs's⟩
  obtain ⟨v', hv', hv't⟩ := Finset.exists_of_ssubset hs's
  exact same_side_eq hs' hs hs'c hsc hs's.1 hts ht_card φ hφ hv' hv't hv hvt
    (hpos s' hs' hs'c hs's.1 v' hv' hv't) (hpos s hs hsc hts v hv hvt)

/-- An interior facet is contained in exactly 2 top-dimensional simplices. -/
theorem interior_two
    (t : Finset (Fin (n + 1) → ℝ))
    (ht : t ∈ T.toComplex.faces)
    (ht_card : t.card = n)
    (ht_int : ¬OnGeometricBoundary t) :
    (T.facetContainers t).ncard = 2 := by
  classical
  -- a nonzero functional vanishing on `t`
  have hspan : Submodule.span ℝ (↑t : Set (Fin (n + 1) → ℝ)) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have h1 : Module.finrank ℝ (Submodule.span ℝ (↑t : Set (Fin (n + 1) → ℝ))) ≤ t.card :=
      finrank_span_finset_le_card t
    rw [htop, finrank_top, Module.finrank_fin_fun, ht_card] at h1
    omega
  obtain ⟨φ, hφne, hφker⟩ := Submodule.exists_le_ker_of_lt_top _ hspan
  have hφ : ∀ u ∈ t, φ u = 0 := fun u hu =>
    LinearMap.mem_ker.1 (hφker (Submodule.subset_span (Finset.mem_coe.2 hu)))
  have hnφ : ∀ u ∈ t, (-φ) u = 0 := fun u hu => by rw [LinearMap.neg_apply, hφ u hu, neg_zero]
  -- it takes both signs on the vertices of the standard simplex
  obtain ⟨i, j, hi, hj⟩ : ∃ i j, 0 < φ (basisVec i) ∧ φ (basisVec j) < 0 := by
    obtain ⟨i, hi⟩ : ∃ i, φ (basisVec i) ≠ 0 := by
      by_contra h
      push_neg at h
      refine hφne (LinearMap.ext fun x => ?_)
      rw [apply_eq_sum_basisVec, LinearMap.zero_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [h k, mul_zero]
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · obtain ⟨j, hj⟩ := exists_basisVec_neg ht ht_int (-φ) hnφ (i := i)
        (by rw [LinearMap.neg_apply]; linarith)
      rw [LinearMap.neg_apply] at hj
      exact ⟨j, i, by linarith, hneg⟩
    · obtain ⟨j, hj⟩ := exists_basisVec_neg ht ht_int φ hφ hpos
      exact ⟨i, j, hpos, hj⟩
  -- one top simplex on each side
  obtain ⟨sp, hsp, hspc, htsp, hsppos⟩ := exists_container_pos ht ht_card φ hφ
    (basisVec_mem_stdSimplex i) hi
  obtain ⟨sn, hsn, hsnc, htsn, hsnpos⟩ := exists_container_pos ht ht_card (-φ) hnφ
    (basisVec_mem_stdSimplex j) (by rw [LinearMap.neg_apply]; linarith)
  have hssp : t ⊂ sp := ⟨htsp, fun hst => by have := Finset.card_le_card hst; omega⟩
  have hssn : t ⊂ sn := ⟨htsn, fun hst => by have := Finset.card_le_card hst; omega⟩
  obtain ⟨vp, hvp, hvpt⟩ := Finset.exists_of_ssubset hssp
  obtain ⟨vn, hvn, hvnt⟩ := Finset.exists_of_ssubset hssn
  rw [Set.ncard_eq_two]
  refine ⟨sp, sn, ?_, ?_⟩
  · rintro rfl
    have h1 := hsppos vp hvp hvpt
    have h2 := hsnpos vp hvp hvpt
    rw [LinearMap.neg_apply] at h2
    linarith
  · ext s
    constructor
    · rintro ⟨hs, hsc, hss⟩
      obtain ⟨v, hv, hvt⟩ := Finset.exists_of_ssubset hss
      have hseq : s = insert v t :=
        eq_insert_of_subset_of_card hss.1 hv hvt (by rw [hsc, ht_card])
      have hφv : φ v ≠ 0 := by
        intro h0
        refine hφne (eq_zero_of_forall_mem_top hs hsc φ fun u hu => ?_)
        rw [hseq, Finset.mem_insert] at hu
        rcases hu with rfl | hu
        · exact h0
        · exact hφ u hu
      rcases lt_or_gt_of_ne hφv with hneg | hpos
      · right
        exact same_side_eq hs hsn hsc hsnc hss.1 htsn ht_card (-φ) hnφ hv hvt hvn hvnt
          (by rw [LinearMap.neg_apply]; linarith) (hsnpos vn hvn hvnt)
      · left
        exact same_side_eq hs hsp hsc hspc hss.1 htsp ht_card φ hφ hv hvt hvp hvpt hpos
          (hsppos vp hvp hvpt)
    · rintro (rfl | rfl)
      · exact ⟨hsp, hspc, hssp⟩
      · exact ⟨hsn, hsnc, hssn⟩

end Triangulation

end Geometry
