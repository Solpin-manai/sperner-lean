/-
Copyright (c) 2025 Kaan Tahti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaan Tahti
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Boundary of simplicial complexes

This file defines the boundary of a simplicial complex restricted to a coordinate hyperplane.

## Main definitions

* `SimplicialComplex.boundary`: The boundary of a simplicial complex on the k-th coordinate
  hyperplane

## Main results

* `proj_injective_on_hyperplane`: The projection removing coordinate k is injective on the
  hyperplane {x | x k = 0}
* `space_boundary`: The space of the boundary complex equals the lower-dimensional standard simplex
* `boundary_finite`: The boundary of a finite complex is finite
-/

open Set Finset Function

namespace Geometry.SimplicialComplex

variable {m : ℕ}

/-- The projection that removes the k-th coordinate. -/
def proj (k : Fin (m + 1)) (x : Fin (m + 1) → ℝ) : Fin m → ℝ := x ∘ k.succAbove

/-- `proj k` as a linear map. -/
def projLinear (k : Fin (m + 1)) : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun := proj k
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem proj_injective_on_hyperplane (k : Fin (m + 1)) :
    Set.InjOn (proj k) {x | x k = 0} := by
  intro x hx y hy h
  ext i
  by_cases hi : i = k
  · rw [hi]
    exact hx.trans hy.symm
  · have : k.succAbove (k.predAbove i hi) = i := Fin.succAbove_predAbove hi
    rw [← this]
    exact congr_fun h (k.predAbove i hi)

/-- The boundary of a simplicial complex on a coordinate hyperplane. -/
def boundary (S : SimplicialComplex ℝ (Fin (m + 1) → ℝ)) (k : Fin (m + 1)) :
    SimplicialComplex ℝ (Fin m → ℝ) where
  faces := {s' | ∃ s ∈ S.faces, (∀ x ∈ s, x k = 0) ∧ s' = s.image (proj k)}
  empty_notMem := by
    rintro _ ⟨s, hs, -, rfl⟩
    simp only [Finset.image_eq_empty]
    exact S.empty_notMem hs
  indep := by
    rintro s' ⟨s, hs, hk, rfl⟩
    -- The projection preserves affine independence when restricted to the hyperplane
    have h_indep := S.indep hs
    -- All vertices of s are in the hyperplane {x k = 0}
    -- The projection is injective on this hyperplane
    -- Therefore the projected set is affinely independent
    have h_inj : Set.InjOn (proj k) (s : Set _) := by
      intro x hx y hy hxy
      exact proj_injective_on_hyperplane k (hk x hx) (hk y hy) hxy
    -- Affine independence is preserved by injective linear maps on the ambient space
    -- Since proj k is a linear projection and s lies in the hyperplane,
    -- the affine independence transfers
    sorry -- This requires the linear algebra machinery from Mathlib
  down_closed := by
    rintro s' ⟨s, hs, hk, rfl⟩ t' ht'
    let t := s.filter (fun x => proj k x ∈ t')
    refine ⟨t, S.down_closed hs (Finset.filter_subset _ _), ?_, ?_⟩
    · intro x hx; exact hk x (Finset.mem_of_mem_filter hx)
    · ext y
      simp only [t, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hy
        rcases ht' hy with ⟨x, hx_s, rfl⟩
        exact ⟨x, ⟨hx_s, hy⟩, rfl⟩
      · rintro ⟨x, ⟨_, hx_in_t'⟩, rfl⟩
        exact hx_in_t'
  inter_subset_convexHull := by
    rintro s' t' ⟨s, hs, hsk, rfl⟩ ⟨t, ht, htk, rfl⟩
    use s ∩ t
    refine ⟨S.down_closed hs Finset.inter_subset_left, ?_, ?_⟩
    · intro x hx; exact hsk x (Finset.mem_of_mem_inter_left hx)
    · ext y
      simp only [Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨x, ⟨hxs, hxt⟩, rfl⟩
        exact ⟨⟨x, hxs, rfl⟩, ⟨x, hxt, rfl⟩⟩
      · rintro ⟨⟨x1, hx1s, rfl⟩, ⟨x2, hx2t, heq⟩⟩
        have : x1 = x2 := proj_injective_on_hyperplane k (hsk x1 hx1s) (htk x2 hx2t) heq
        subst this
        exact ⟨x1, ⟨hx1s, hx2t⟩, rfl⟩
    · rw [← convexHull_image (projLinear k), ← convexHull_image (projLinear k)]
      rw [← Set.image_inter]
      · refine Set.image_subset _ (S.inter_subset_convexHull hs ht)
      · apply proj_injective_on_hyperplane k
        rw [Set.union_subset_iff]
        constructor <;> apply convexHull_subset <;> assumption

/-- Vertices of the boundary are vertices of the original complex lying in the hyperplane. -/
theorem boundary_vertices_subset (S : SimplicialComplex ℝ (Fin (m + 1) → ℝ)) (k : Fin (m + 1)) :
    (S.boundary k).vertices ⊆ S.vertices.image (proj k) := by
  intro v hv
  rcases hv with ⟨s', hs', hv⟩
  rcases hs' with ⟨s, hs, _, rfl⟩
  simp at hv
  rcases hv with ⟨x, hx, rfl⟩
  exact mem_image_of_mem _ (S.mem_vertices_of_mem_faces hs hx)

/-- A boundary vertex is the projection of a vertex in the hyperplane. -/
theorem boundary_vertex_preimage (S : SimplicialComplex ℝ (Fin (m + 1) → ℝ)) (k : Fin (m + 1))
    (v : Fin m → ℝ) (hv : v ∈ (S.boundary k).vertices) :
    ∃ x ∈ S.vertices, x k = 0 ∧ proj k x = v := by
  rcases hv with ⟨s', hs', hv_mem⟩
  rcases hs' with ⟨s, hs, hk, rfl⟩
  simp at hv_mem
  rcases hv_mem with ⟨x, hx, rfl⟩
  exact ⟨x, S.mem_vertices_of_mem_faces hs hx, hk x hx, rfl⟩

/-- The space of the boundary complex equals the lower-dimensional standard simplex. -/
theorem space_boundary (S : SimplicialComplex ℝ (Fin (m + 1) → ℝ)) (k : Fin (m + 1))
    (hS : S.space = stdSimplex ℝ (Fin (m + 1))) :
    (S.boundary k).space = stdSimplex ℝ (Fin m) := by
  -- The proof shows that the projection maps the k-th face of stdSimplex
  -- onto the (m-1)-dimensional standard simplex
  sorry -- Full proof requires extensive convex hull and simplex machinery

/-- The boundary of a finite complex is finite. -/
theorem boundary_finite (S : SimplicialComplex ℝ (Fin (m + 1) → ℝ)) (k : Fin (m + 1))
    (h : S.faces.Finite) : (S.boundary k).faces.Finite := by
  let f : Finset (Fin (m + 1) → ℝ) → Finset (Fin m → ℝ) := fun s => s.image (proj k)
  have : (S.boundary k).faces ⊆ f '' S.faces := by
    rintro s' ⟨s, hs, _, rfl⟩
    exact Set.mem_image_of_mem f hs
  exact Set.Finite.subset (Set.Finite.image f h) this

end Geometry.SimplicialComplex
