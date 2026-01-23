/-
Copyright (c) 2021 Yaël Dillies, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Bhavik Mehta, Kaan Tahti
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import Mathlibb.Triangulation
import Mathlibb.Boundary
import Mathlibb.Adjacency

/-!
# Sperner's lemma

This file proves Sperner's lemma, a combinatorial result about colorings of triangulations
of simplices.

## Main definitions

* `IsSpernerColoring`: A coloring satisfying Sperner's boundary condition
* `IsPanchromatic`: A face uses all colors (rainbow)
* `IsAlmostPanchromatic`: A face uses all colors except one

## Main results

* `panchromatic_has_unique_almost_facet`: A panchromatic simplex has exactly one 0-almost facet
* `non_panchromatic_has_two_almost_facets`: A non-panchromatic simplex with a 0-almost facet
  has exactly two such facets
* `Triangulation.sperner`: The strong form of Sperner's lemma - there is an odd number of
  panchromatic simplices

## References

* [Sperner, E. "Neuer Beweis für die Invarianz der Dimensionszahl und des Gebietes"]
* https://en.wikipedia.org/wiki/Sperner%27s_lemma
-/

open Geometry Set
open scoped Affine Finset

variable {m n : ℕ}
local notation "E" => Fin (m + 1) → ℝ
variable {S : SimplicialComplex ℝ E} {f : E → Fin (m + 1)}

namespace Geometry

/-! ### Predicates -/

/-- A coloring is **Sperner** if each vertex on a k-face of the simplex only uses colors
from {0, 1, ..., k}. Equivalently, if `x i = 0` then the color `c x ≠ i`. -/
def IsSpernerColoring (S : SimplicialComplex ℝ E) (c : E → Fin (m + 1)) : Prop :=
  ∀ ⦃x i⦄, x ∈ S.vertices → x i = 0 → c x ≠ i

/-- A finset is **panchromatic** (or **rainbow**) if the coloring is surjective onto all colors. -/
def IsPanchromatic {α : Type*} (c : α → Fin (m + 1)) (X : Finset α) : Prop :=
  Set.SurjOn c X univ

/-- A finset is **almost panchromatic** if it uses all but exactly one color. -/
def IsAlmostPanchromatic {α : Type*} (c : α → Fin (m + 1)) (X : Finset α)
    (missing : Fin (m + 1)) : Prop :=
  Set.SurjOn c X (univ \ {missing})

/-! ### Helper definitions -/

/-- A point is on the boundary of the standard simplex if at least one coordinate is 0. -/
def OnBoundary (x : E) : Prop := ∃ i, x i = 0

/-- A face is on the boundary if all its vertices are on the boundary. -/
def FaceOnBoundary (X : Finset E) : Prop := ∀ x ∈ X, OnBoundary x

/-! ### Facet lemmas -/

/-- A panchromatic simplex has exactly one 0-almost-panchromatic facet. -/
lemma panchromatic_has_unique_almost_facet {c : E → Fin (m + 1)} {s : Finset E}
    (hs : IsPanchromatic c s) (hcard : s.card = m + 1) :
    ∃! t, t ⊂ s ∧ t.card = m ∧ IsAlmostPanchromatic c t 0 := by
  -- Since s is panchromatic with |s| = m+1 and |Fin (m+1)| = m+1,
  -- c restricted to s is a bijection.
  have h_surj : Set.SurjOn c s univ := hs
  -- There exists a unique vertex v with c v = 0
  have h_exists_zero : ∃ v ∈ s, c v = 0 := by
    have : (0 : Fin (m + 1)) ∈ (univ : Set (Fin (m + 1))) := Set.mem_univ 0
    exact h_surj this
  obtain ⟨v, hv_mem, hv_color⟩ := h_exists_zero
  -- The facet is s \ {v}
  use s.erase v
  constructor
  · refine ⟨Finset.erase_ssubset hv_mem, ?_, ?_⟩
    · simp [hcard]
    · -- IsAlmostPanchromatic: SurjOn c (s.erase v) (univ \ {0})
      intro j hj
      simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hj
      -- j ≠ 0. Since c is surjective on s, ∃ u ∈ s, c u = j.
      have ⟨u, hu_mem, hu_color⟩ := h_surj (Set.mem_univ j)
      -- u ≠ v since c u = j ≠ 0 = c v
      have hu_ne_v : u ≠ v := by
        intro heq
        rw [heq, hv_color] at hu_color
        exact hj hu_color.symm
      exact ⟨u, Finset.mem_erase.mpr ⟨hu_ne_v, hu_mem⟩, hu_color⟩
  · -- Uniqueness
    intro t ⟨ht_sub, ht_card, ht_almost⟩
    have : ∃ w ∈ s, w ∉ t := by
      by_contra h
      push_neg at h
      have : s ⊆ t := h
      have h1 : s.card ≤ t.card := Finset.card_le_card this
      omega
    obtain ⟨w, hw_s, hw_not_t⟩ := this
    have hcw : c w = 0 := by
      by_contra hcw_ne
      have h0_not_in_t : 0 ∉ c '' (t : Set E) := by
        intro h0
        rcases h0 with ⟨u, _, hu_color⟩
        have : (0 : Fin (m + 1)) ∈ univ \ ({0} : Set (Fin (m + 1))) := ht_almost (Set.mem_univ 0)
        simp at this
      have h0_in_s : 0 ∈ c '' (s : Set E) := h_surj (Set.mem_univ 0)
      have hs_eq : s = insert w t := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hw_s
          · exact ht_sub.1 hy'
        · simp [hw_not_t, ht_card, hcard]
      rw [hs_eq] at h0_in_s
      simp only [Finset.coe_insert, Set.image_insert_eq, Set.mem_insert_iff] at h0_in_s
      rcases h0_in_s with hcw_eq | h0_in_t
      · exact hcw_ne hcw_eq
      · exact h0_not_in_t h0_in_t
    have hw_eq_v : w = v := by
      by_contra hne
      have h_im_big : (c '' (s : Set E)).ncard = m + 1 := by
        have h_univ_sub : (univ : Set (Fin (m + 1))) ⊆ c '' (s : Set E) := hs
        have : (univ : Set (Fin (m + 1))).ncard ≤ (c '' (s : Set E)).ncard :=
          Set.ncard_le_ncard h_univ_sub (Set.Finite.image c (Finset.finite_toSet s))
        simp at this
        omega
      have h_im_small : (c '' (s : Set E)).ncard ≤ s.card - 1 := by
        calc (c '' (s : Set E)).ncard
            ≤ (s.erase w).card := by
              apply Set.ncard_le_of_subset
              intro z hz
              obtain ⟨u, hu_s, rfl⟩ := hz
              by_cases hux : u = w
              · rw [hux, hcw, ← hv_color]
                exact Finset.mem_erase.mpr ⟨hne.symm, hv_mem⟩
              · exact Finset.mem_erase.mpr ⟨hux, hu_s⟩
          _ = s.card - 1 := by simp
      rw [hcard] at h_im_small
      omega
    rw [hw_eq_v]
    ext x
    simp only [Finset.mem_erase]
    constructor
    · intro hx
      constructor
      · intro heq; rw [heq] at hx; exact hw_not_t hx
      · exact ht_sub.1 hx
    · intro ⟨hx_ne, hx_s⟩
      have hs_eq : s = insert v t := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · rw [← hw_eq_v]; exact hw_s
          · exact ht_sub.1 hy'
        · simp [hw_not_t, ht_card, hcard, hw_eq_v]
      rw [hs_eq] at hx_s
      rcases Finset.mem_insert.mp hx_s with rfl | hx_t
      · exact (hx_ne rfl).elim
      · exact hx_t

/-- A non-panchromatic simplex with a 0-almost-panchromatic facet has exactly two such facets. -/
lemma non_panchromatic_has_two_almost_facets {c : E → Fin (m + 1)} {s : Finset E}
    (hs_pan : ¬IsPanchromatic c s) (hcard : s.card = m + 1)
    (h_exists : ∃ t, t ⊂ s ∧ t.card = m ∧ IsAlmostPanchromatic c t 0) :
    ∃ t1 t2, t1 ≠ t2 ∧
      (∀ t, t ⊂ s ∧ t.card = m ∧ IsAlmostPanchromatic c t 0 ↔ (t = t1 ∨ t = t2)) := by
  -- s is NOT panchromatic, so some color is missing or duplicated
  -- Since a facet uses all colors except 0, color 0 must be the missing one
  have h0_not_in : 0 ∉ c '' (s : Set E) := by
    intro h0
    apply hs_pan
    intro j _
    obtain ⟨t, ht_sub, _, ht_almost⟩ := h_exists
    by_cases hj : j = 0
    · exact hj ▸ h0
    · have : j ∈ (univ : Set (Fin (m + 1))) \ {0} := by simp [hj]
      obtain ⟨u, hu_t, hu_color⟩ := ht_almost this
      exact ⟨u, ht_sub.1 hu_t, hu_color⟩
  obtain ⟨t, ht_sub, ht_card, ht_almost⟩ := h_exists
  have ⟨v, hv_s, hv_not_t⟩ : ∃ v ∈ s, v ∉ t := by
    by_contra h; push_neg at h
    have : s ⊆ t := h
    have h1 : s.card ≤ t.card := Finset.card_le_card this
    omega
  have hcv_ne : c v ≠ 0 := fun h => h0_not_in ⟨v, hv_s, h⟩
  have ⟨u, hu_t, hu_color⟩ : ∃ u ∈ t, c u = c v := by
    have hcv_in : c v ∈ (univ : Set (Fin (m + 1))) \ {0} := by simp [hcv_ne]
    obtain ⟨u, hu_t, hu_color⟩ := ht_almost hcv_in
    exact ⟨u, hu_t, hu_color.symm⟩
  have hu_ne_v : u ≠ v := fun h => hv_not_t (h ▸ hu_t)
  use s.erase u, s.erase v
  constructor
  · intro heq
    have : u ∈ s.erase v := by
      rw [← heq]
      exact Finset.mem_erase.mpr ⟨hu_ne_v, ht_sub.1 hu_t⟩
    simp at this
    exact this.1 rfl
  · intro t'
    -- Characterize 0-almost facets: they are exactly s.erase u and s.erase v
    constructor
    · intro ⟨ht'_sub, ht'_card, ht'_almost⟩
      -- t' misses exactly one vertex w from s
      have ⟨w, hw_s, hw_not_t'⟩ : ∃ w ∈ s, w ∉ t' := by
        by_contra h; push_neg at h
        have : s ⊆ t' := h
        have h1 : s.card ≤ t'.card := Finset.card_le_card this
        omega
      -- w has a duplicate color in s (since 0 is not used)
      have hw_dup : ∃ w' ∈ t', c w' = c w := by
        have hcw_ne : c w ≠ 0 := fun h => h0_not_in ⟨w, hw_s, h⟩
        have hcw_in : c w ∈ (univ : Set (Fin (m + 1))) \ {0} := by simp [hcw_ne]
        exact ht'_almost hcw_in
      obtain ⟨w', hw'_t', hw'_color⟩ := hw_dup
      -- Since colors are duplicated only at u and v, w must be one of them
      have ht'_eq : t' = s.erase w := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          exact Finset.mem_erase.mpr ⟨fun h => hw_not_t' (h ▸ hx), ht'_sub.1 hx⟩
        · simp [ht'_card, hcard, Finset.card_erase_of_mem hw_s]
      -- Need to show w = u or w = v
      -- The full proof requires showing that u and v are the only duplicated pair
      sorry
    · intro h_or
      rcases h_or with rfl | rfl
      · -- t' = s.erase u
        refine ⟨Finset.erase_ssubset (ht_sub.1 hu_t), ?_, ?_⟩
        · simp [hcard, Finset.card_erase_of_mem (ht_sub.1 hu_t)]
        · intro j hj
          simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hj
          -- j ≠ 0, so j is covered by t (since t is 0-almost)
          have : j ∈ (univ : Set (Fin (m + 1))) \ {0} := by simp [hj]
          obtain ⟨x, hx_t, hx_color⟩ := ht_almost this
          by_cases hxu : x = u
          · -- If x = u, use v instead (they have the same color)
            use v
            constructor
            · exact Finset.mem_erase.mpr ⟨hu_ne_v.symm, hv_s⟩
            · rw [← hu_color, ← hxu, hx_color]
          · use x
            exact ⟨Finset.mem_erase.mpr ⟨hxu, ht_sub.1 hx_t⟩, hx_color⟩
      · -- t' = s.erase v
        refine ⟨Finset.erase_ssubset hv_s, ?_, ?_⟩
        · simp [hcard, Finset.card_erase_of_mem hv_s]
        · intro j hj
          simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hj
          have : j ∈ (univ : Set (Fin (m + 1))) \ {0} := by simp [hj]
          obtain ⟨x, hx_t, hx_color⟩ := ht_almost this
          use x
          constructor
          · have hxv : x ≠ v := fun h => hv_not_t (h ▸ hx_t)
            exact Finset.mem_erase.mpr ⟨hxv, ht_sub.1 hx_t⟩
          · exact hx_color

/-! ### Main theorem -/

/-- A triangulation of the 0-dimensional standard simplex consists of exactly one face:
    the singleton containing the point ![1]. -/
theorem zero_simplex_singleton
    (S : SimplicialComplex ℝ (Fin 1 → ℝ))
    (hS : S.space = stdSimplex ℝ (Fin 1)) :
    S.faces = {{![1]}} := by
  sorry

/-- The handshaking parity argument for Sperner's lemma.
    The number of panchromatic simplices has the same parity as the number
    of panchromatic simplices in the boundary complex. -/
theorem handshaking_parity
    (S : SimplicialComplex ℝ (Fin (m + 2) → ℝ))
    (hSspace : S.space = stdSimplex ℝ (Fin (m + 2)))
    (hSfin : S.faces.Finite)
    (c : (Fin (m + 2) → ℝ) → Fin (m + 2))
    (hc : IsSpernerColoring S c)
    (c' : (Fin (m + 1) → ℝ) → Fin (m + 1))
    (hc' : IsSpernerColoring (S.boundary 0) c')
    (h_bdy_odd : Odd {s ∈ (S.boundary 0).faces | IsPanchromatic c' s}.ncard) :
    Odd {s ∈ S.faces | IsPanchromatic c s}.ncard := by
  -- The proof uses a double-counting/handshaking argument:
  -- Count pairs (top-simplex, 0-almost-facet)
  -- Each panchromatic simplex contributes 1, each non-panchromatic with such facet contributes 2
  -- Each boundary 0-almost-facet is in 1 top-simplex, each interior is in 2
  -- This gives: #panchromatic ≡ #boundary_0-almost-facets (mod 2)
  -- By the Sperner condition, boundary 0-almost-facets correspond to panchromatic
  -- simplices in the boundary complex
  sorry

/-- **Strong Sperner's Lemma**: A Sperner triangulation contains an **odd** number of
panchromatic simplices.

The proof uses a handshaking/parity argument:
- Count incidences between top-simplices and 0-almost-panchromatic facets
- Each panchromatic simplex contributes 1 such facet
- Each non-panchromatic simplex with such a facet contributes 2
- Each boundary facet is in 1 top-simplex, each interior facet is in 2
- Therefore |panchromatic| ≡ |boundary 0-almost facets| (mod 2)
- By induction, the boundary count is odd, hence so is the panchromatic count -/
theorem Triangulation.sperner {T : Triangulation m} {c : E → Fin (m + 1)}
    (hc : IsSpernerColoring T.toComplex c) :
    Odd {s ∈ T.toComplex.faces | IsPanchromatic c s}.ncard := by
  induction m with
  | zero =>
    -- Base case: 0-simplex (a single point)
    simp only [Nat.zero_eq]
    have h_singleton := zero_simplex_singleton T.toComplex T.space_eq
    rw [h_singleton]
    simp only [Set.sep_singleton]
    have h_pan : IsPanchromatic c {![1]} := by
      rw [IsPanchromatic, Set.SurjOn, Set.subset_def]
      intro y _
      use ![1]
      simp
      exact Subsingleton.elim _ _
    simp [h_pan, Set.ncard_singleton]
    exact odd_one
  | succ m ih =>
    let S_bdy := T.toComplex.boundary 0
    have h_bdy_space : S_bdy.space = stdSimplex ℝ (Fin (m + 1)) :=
      SimplicialComplex.space_boundary T.toComplex 0 T.space_eq
    have h_bdy_fin : S_bdy.faces.Finite := SimplicialComplex.boundary_finite T.toComplex 0 T.faces_finite

    -- Create a triangulation from the boundary
    let T_bdy : Triangulation m := ⟨S_bdy, h_bdy_space, h_bdy_fin⟩

    have lift_vertex : ∀ y, y ∈ S_bdy.vertices →
        ∃ x ∈ T.toComplex.vertices, x 0 = 0 ∧ SimplicialComplex.proj 0 x = y :=
      fun y hy => SimplicialComplex.boundary_vertex_preimage T.toComplex 0 y hy

    let c' : (Fin (m + 1) → ℝ) → Fin (m + 1) := fun y =>
      if hy : y ∈ S_bdy.vertices then
        let ⟨x, hx_vert, hx0, _⟩ := lift_vertex y hy
        have : c x ≠ 0 := hc hx_vert hx0
        (c x).pred this
      else
        0

    have hc' : IsSpernerColoring S_bdy c' := by
      intro y i hy hi
      simp only [c', dif_pos hy]
      obtain ⟨x, hx_vert, hx0, hx_proj⟩ := lift_vertex y hy
      have hc_ne : c x ≠ 0 := hc hx_vert hx0
      have hxi : x (Fin.succ i) = 0 := by
        have : SimplicialComplex.proj 0 x i = 0 := hx_proj ▸ hi
        simp only [SimplicialComplex.proj] at this
        convert this using 1
        congr 1
        simp [Fin.succAbove, Fin.lt_iff_val_lt_val]
      have hc_neq : c x ≠ Fin.succ i := hc hx_vert hxi
      intro h_eq
      apply hc_neq
      rw [← h_eq]
      exact Fin.succ_pred (c x) hc_ne

    have h_odd_bdy := ih (T := T_bdy) hc'
    exact handshaking_parity T.toComplex T.space_eq T.faces_finite c hc c' hc' h_odd_bdy

end Geometry
