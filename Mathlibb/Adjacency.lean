/-
Copyright (c) 2025 Kaan Tahti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaan Tahti
-/
import Mathlibb.Triangulation

/-!
# Adjacency properties of simplicial complexes

This file re-exports adjacency-related definitions and theorems from `Triangulation.lean`
for use in Sperner's lemma.

## Main definitions

* `IsFacetOf`: A face has codimension 1 in a simplex (re-exported from Triangulation)
* `OnGeometricBoundary`: A face lies on a coordinate hyperplane (re-exported from Triangulation)

## Main results

The key results about facet containment are now in `Triangulation.lean`:
* `Triangulation.boundary_one`: A boundary facet is in exactly 1 top simplex
* `Triangulation.interior_two`: An interior facet is in exactly 2 top simplices

## Implementation notes

This file serves as a compatibility layer, re-exporting definitions from the
Triangulation module. The main geometric proofs are in `Triangulation.lean`.

## References

* [Sperner, E. "Neuer Beweis für die Invarianz der Dimensionszahl und des Gebietes"]
-/

open Set Finset

namespace Geometry.SimplicialComplex

variable {n : ℕ}

/-- A face is a facet of a simplex if it has codimension 1. -/
def IsFacetOf (t s : Finset (Fin (n + 1) → ℝ)) : Prop :=
  t ⊂ s ∧ t.card + 1 = s.card

/-- The set of top-dimensional simplices containing a given face. -/
def containingSimplices (S : SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (t : Finset (Fin (n + 1) → ℝ)) (dim : ℕ) : Set (Finset (Fin (n + 1) → ℝ)) :=
  {s ∈ S.faces | s.card = dim + 1 ∧ t ⊂ s}

/-- A face lies on the geometric boundary of the standard simplex if all its vertices
    have some common coordinate equal to zero. -/
def OnGeometricBoundary (t : Finset (Fin (n + 1) → ℝ)) : Prop :=
  ∃ k : Fin (n + 1), ∀ x ∈ t, x k = 0

/-!
## Helper Lemmas

These establish key properties of affinely independent sets in hyperplanes.
-/

/-- Points in the standard simplex lying on a coordinate hyperplane form a lower-dimensional simplex.
    Specifically, if a set of affinely independent points all have xₖ = 0, the set has at most n points. -/
lemma affineIndependent_on_hyperplane_card_le
    {s : Finset (Fin (n + 1) → ℝ)}
    (hs_indep : AffineIndependent ℝ (Subtype.val : s → Fin (n + 1) → ℝ))
    (k : Fin (n + 1))
    (hk : ∀ x ∈ s, x k = 0) :
    s.card ≤ n := by
  -- The hyperplane {x | x k = 0} has dimension n-1 in ℝⁿ⁺¹
  -- An affinely independent set in an n-dimensional space has at most n+1 points
  -- So an affinely independent set in the hyperplane has at most n points
  by_contra h_gt
  push_neg at h_gt
  -- s has at least n+1 points, all affinely independent, all on a hyperplane of dimension n-1
  -- This is impossible since affine dimension of hyperplane is n-1, so at most n points
  have h_card : n + 1 ≤ s.card := h_gt
  -- The affine span of s lies in the hyperplane
  have h_span_sub : affineSpan ℝ (s : Set (Fin (n + 1) → ℝ)) ≤
      (LinearMap.ker (LinearMap.proj k)).toAffineSubspace := by
    apply affineSpan_le.mpr
    intro x hx
    simp only [Submodule.toAffineSubspace_coe, LinearMap.mem_ker, LinearMap.proj_apply]
    exact hk x hx
  -- The hyperplane has finite dimension n
  have h_dim : Module.finrank ℝ (LinearMap.ker (LinearMap.proj k)) = n := by
    have : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := Module.finrank_fin_fun ℝ
    have h_range : Module.finrank ℝ (LinearMap.range (LinearMap.proj k)) = 1 := by
      have : LinearMap.range (LinearMap.proj k) = ⊤ := LinearMap.range_proj k
      simp [this]
    have := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj (R := ℝ) k)
    omega
  -- Affinely independent set has card ≤ finrank + 1
  have h_card_bound := AffineIndependent.card_le_finrank_succ hs_indep
  -- finrank of the subspace is at most n (the dimension of the hyperplane)
  have h_finrank_bound : Module.finrank ℝ (affineSpan ℝ (s : Set _)).direction ≤ n := by
    calc Module.finrank ℝ (affineSpan ℝ (s : Set _)).direction
        ≤ Module.finrank ℝ ((LinearMap.ker (LinearMap.proj k)).toAffineSubspace).direction := by
          apply Submodule.finrank_le_finrank_of_le
          exact AffineSubspace.direction_le h_span_sub
      _ = Module.finrank ℝ (LinearMap.ker (LinearMap.proj k)) := by
          simp [Submodule.toAffineSubspace]
      _ = n := h_dim
  omega

/-- Two top-simplices sharing a codim-1 face are either equal or intersect exactly in that face. -/
lemma simplices_same_side_eq
    (S : SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (s1 s2 : Finset (Fin (n + 1) → ℝ))
    (hs1 : s1 ∈ S.faces) (hs2 : s2 ∈ S.faces)
    (hs1_card : s1.card = n + 1) (hs2_card : s2.card = n + 1)
    (t : Finset (Fin (n + 1) → ℝ))
    (ht_sub_s1 : t ⊂ s1) (ht_sub_s2 : t ⊂ s2)
    (ht_card : t.card = n) :
    s1 = s2 ∨ (s1 ∩ s2 = t) := by
  have h_inter_face : s1 ∩ s2 ∈ S.faces := by
    apply S.down_closed hs1 Finset.inter_subset_left
  have ht_sub_inter : t ⊆ s1 ∩ s2 := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨ht_sub_s1.1 hx, ht_sub_s2.1 hx⟩
  have h_inter_card_ge : (s1 ∩ s2).card ≥ n := Finset.card_le_card ht_sub_inter
  have h_inter_card_le : (s1 ∩ s2).card ≤ n + 1 := by
    calc (s1 ∩ s2).card ≤ s1.card := Finset.card_inter_le_min s1 s2 |>.trans (min_le_left _ _)
      _ = n + 1 := hs1_card
  interval_cases h : (s1 ∩ s2).card
  · right
    exact Finset.eq_of_subset_of_card_le ht_sub_inter (by omega)
  · left
    have h_eq_s1 : s1 ∩ s2 = s1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h_eq_s2 : s1 ∩ s2 = s2 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact h_eq_s1.symm.trans h_eq_s2

end Geometry.SimplicialComplex
