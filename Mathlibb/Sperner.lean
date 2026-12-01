/-
Copyright (c) 2021 Yaël Dillies, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Bhavik Mehta, Sol Manai
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlibb.Triangulation
import Mathlibb.Boundary

/-!
# Sperner's lemma

This file proves Sperner's lemma, a combinatorial result about colorings of triangulations
of simplices.

## Main definitions

* `IsSpernerColoring`: A coloring satisfying Sperner's boundary condition
* `IsPanchromatic`: A face uses all colors (rainbow)
* `IsAlmostPanchromatic`: A face uses all colors except one

## Main results

* `card_doors_mod_two`: a simplex has one door (a facet carrying exactly the nonzero colours) if
  it is panchromatic, and none or two otherwise
* `boundaryColoring`: the colouring induced on the facet `x 0 = 0` of the standard simplex
* `sperner_step`: the door-counting step, from the boundary facet to the whole simplex
* `Triangulation.sperner`: The strong form of Sperner's lemma - there is an odd number of
  panchromatic simplices

## Proof

Induction on the dimension. A *door* is a face with `m + 1` vertices carrying exactly the colours
`1, …, m + 1`. Count the pairs (top simplex, door inside it) in two ways. A panchromatic top simplex
has one door, any other top simplex has none or two. A door on the boundary of the standard simplex
lies in one top simplex, a door inside lies in two (`Triangulation.boundary_one`,
`Triangulation.interior_two`). Hence the number of panchromatic simplices has the parity of the
number of boundary doors. By the Sperner condition the boundary doors all lie on the facet
`x 0 = 0`, where they are the panchromatic simplices of the boundary triangulation for the induced
colouring; their number is odd by induction.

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

/-! ### Doors of a simplex

A *door* of a simplex `s` with `M + 1` vertices is a facet (a subset with `M` vertices) carrying all
the `M` nonzero colours. -/

section Doors

variable {α : Type*} [DecidableEq α] {M : ℕ} {c : α → Fin (M + 1)} {s : Finset α}

/-- A set of `M` points cannot carry the `M` nonzero colours on a proper subset. -/
theorem not_isAlmostPanchromatic_erase {t : Finset α} (htc : t.card = M) {u : α} (hu : u ∈ t) :
    ¬IsAlmostPanchromatic c (t.erase u) 0 := by
  intro h
  have hsurj : Set.SurjOn c ↑(t.erase u) ↑((Finset.univ : Finset (Fin (M + 1))).erase 0) := by
    intro j hj
    exact h (by simpa using hj)
  have hle := Finset.card_le_card_of_surjOn c hsurj
  have h1 := Finset.card_erase_add_one hu
  rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin] at hle
  omega

open Classical in
/-- **Doors of a simplex.** A simplex with `M + 1` vertices coloured in `Fin (M + 1)` has exactly
one door if it is panchromatic, and none or two otherwise. `D` is any finite set listing its
doors. -/
theorem card_doors_mod_two (hcard : s.card = M + 1) (D : Finset (Finset α))
    (hD : ∀ t, t ∈ D ↔ t ⊂ s ∧ t.card = M ∧ IsAlmostPanchromatic c t 0) :
    D.card % 2 = if IsPanchromatic c s then 1 else 0 := by
  -- a facet is the simplex minus a vertex
  have hfacet : ∀ t, t ⊂ s → t.card = M → ∃ v ∈ s, t = s.erase v := by
    intro t hts htc
    obtain ⟨v, hv, hvt⟩ := Finset.exists_of_ssubset hts
    refine ⟨v, hv, Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_erase.2 ⟨fun h => hvt (h ▸ hx), hts.1 hx⟩) ?_⟩
    have := Finset.card_erase_add_one hv
    omega
  have herase : ∀ v ∈ s, IsAlmostPanchromatic c (s.erase v) 0 → s.erase v ∈ D := by
    intro v hv h
    refine (hD _).2 ⟨Finset.erase_ssubset hv, ?_, h⟩
    have := Finset.card_erase_add_one hv
    omega
  split_ifs with hpan
  · -- panchromatic: the only door is opposite the vertex of colour `0`
    obtain ⟨v₀, hv₀, hc₀⟩ := hpan (Set.mem_univ 0)
    have hv₀' : v₀ ∈ s := Finset.mem_coe.1 hv₀
    have hDeq : D = {s.erase v₀} := by
      ext t
      rw [Finset.mem_singleton]
      constructor
      · intro ht
        obtain ⟨hts, htc, halm⟩ := (hD t).1 ht
        obtain ⟨v, hv, rfl⟩ := hfacet t hts htc
        by_contra hne
        have hvv : v₀ ≠ v := fun h => hne (by rw [h])
        refine not_isAlmostPanchromatic_erase (c := c) htc (Finset.mem_erase.2 ⟨hvv, hv₀'⟩) ?_
        intro j hj
        obtain ⟨x, hx, hxj⟩ := halm hj
        refine ⟨x, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨?_, Finset.mem_coe.1 hx⟩), hxj⟩
        rintro rfl
        have hj0 : j ≠ 0 := by simpa using hj
        exact hj0 (hxj.symm.trans hc₀)
      · rintro rfl
        refine herase v₀ hv₀' ?_
        intro j hj
        have hj0 : j ≠ 0 := by simpa using hj
        obtain ⟨x, hx, hxj⟩ := hpan (Set.mem_univ j)
        refine ⟨x, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨?_, Finset.mem_coe.1 hx⟩), hxj⟩
        rintro rfl
        exact hj0 (hxj.symm.trans hc₀)
    rw [hDeq, Finset.card_singleton]
  · by_cases hne : D.Nonempty
    · -- not panchromatic, with a door opposite `v`: the colour of `v` is repeated at exactly
      -- one other vertex `u`, and the doors are the facets opposite `u` and `v`
      obtain ⟨t, ht⟩ := hne
      obtain ⟨hts, htc, halm⟩ := (hD t).1 ht
      obtain ⟨v, hv, rfl⟩ := hfacet t hts htc
      have hcv : c v ≠ 0 := by
        intro h0
        apply hpan
        intro j _
        by_cases hj : j = 0
        · exact ⟨v, Finset.mem_coe.2 hv, h0.trans hj.symm⟩
        · obtain ⟨x, hx, hxj⟩ := halm (show j ∈ (univ : Set (Fin (M + 1))) \ {0} by simp [hj])
          exact ⟨x, Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hx)), hxj⟩
      obtain ⟨u, hu, huv⟩ := halm (show c v ∈ (univ : Set (Fin (M + 1))) \ {0} by simp [hcv])
      obtain ⟨huv_ne, hus⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hu)
      have hDeq : D = {s.erase u, s.erase v} := by
        ext t'
        rw [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ht'
          obtain ⟨hts', htc', halm'⟩ := (hD t').1 ht'
          obtain ⟨w, hw, rfl⟩ := hfacet t' hts' htc'
          by_contra hne
          push_neg at hne
          have hwu : u ≠ w := fun h => hne.1 (by rw [h])
          have hwv : v ≠ w := fun h => hne.2 (by rw [h])
          refine not_isAlmostPanchromatic_erase (c := c) htc' (Finset.mem_erase.2 ⟨hwu, hus⟩) ?_
          intro j hj
          obtain ⟨x, hx, hxj⟩ := halm' hj
          by_cases hxu : x = u
          · exact ⟨v, Finset.mem_coe.2 (Finset.mem_erase.2
              ⟨Ne.symm huv_ne, Finset.mem_erase.2 ⟨hwv, hv⟩⟩), by rw [← huv, ← hxu, hxj]⟩
          · exact ⟨x, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hxu, Finset.mem_coe.1 hx⟩), hxj⟩
        · rintro (rfl | rfl)
          · refine herase u hus ?_
            intro j hj
            obtain ⟨x, hx, hxj⟩ := halm hj
            by_cases hxu : x = u
            · exact ⟨v, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨Ne.symm huv_ne, hv⟩),
                by rw [← huv, ← hxu, hxj]⟩
            · exact ⟨x, Finset.mem_coe.2 (Finset.mem_erase.2
                ⟨hxu, Finset.mem_of_mem_erase (Finset.mem_coe.1 hx)⟩), hxj⟩
          · exact ht
      have hne' : s.erase u ≠ s.erase v := by
        intro h
        have hmem : v ∈ s.erase u := Finset.mem_erase.2 ⟨Ne.symm huv_ne, hv⟩
        rw [h] at hmem
        exact Finset.notMem_erase v s hmem
      rw [hDeq, Finset.card_pair hne']
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]

end Doors

/-! ### Counting lemmas -/

/-- A sum of natural numbers whose terms are odd exactly on `p` has the parity of the number of
elements satisfying `p`. -/
theorem sum_mod_two_eq_card_filter {α : Type*} (s : Finset α) (f : α → ℕ) (p : α → Prop)
    [DecidablePred p] (h : ∀ a ∈ s, f a % 2 = if p a then 1 else 0) :
    (∑ a ∈ s, f a) % 2 = (s.filter p).card % 2 := by
  rw [Finset.sum_nat_mod, Finset.card_filter, Finset.sum_congr rfl h]

/-- A panchromatic face of a triangulation is a top simplex. -/
theorem card_of_isPanchromatic {T : Triangulation m} {c : E → Fin (m + 1)} {s : Finset E}
    (hs : s ∈ T.toComplex.faces) (hpan : IsPanchromatic c s) : s.card = m + 1 := by
  refine le_antisymm (Triangulation.card_le_of_mem_faces hs) ?_
  have hsurj : Set.SurjOn c ↑s ↑(Finset.univ : Finset (Fin (m + 1))) := fun j _ =>
    hpan (Set.mem_univ j)
  simpa using Finset.card_le_card_of_surjOn c hsurj

/-! ### The colouring induced on the facet `x 0 = 0` -/

/-- The colouring induced by `c` on the facet `x 0 = 0`, identified with the standard simplex of
one dimension less: the colour of `y` is the colour of `(0, y)`, shifted down by one. -/
def boundaryColoring (c : (Fin (m + 1 + 1) → ℝ) → Fin (m + 1 + 1)) (y : Fin (m + 1) → ℝ) :
    Fin (m + 1) :=
  if h : c (Fin.cons 0 y) = 0 then 0 else (c (Fin.cons 0 y)).pred h

/-- A point of the hyperplane `x 0 = 0` is recovered from its projection. -/
theorem cons_zero_proj {x : Fin (m + 1 + 1) → ℝ} (hx : x 0 = 0) :
    (Fin.cons 0 (SimplicialComplex.proj 0 x) : Fin (m + 1 + 1) → ℝ) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [hx]
  · simp [SimplicialComplex.proj]

theorem succ_boundaryColoring {c : (Fin (m + 1 + 1) → ℝ) → Fin (m + 1 + 1)}
    {x : Fin (m + 1 + 1) → ℝ} (hx : x 0 = 0) (hcx : c x ≠ 0) :
    (boundaryColoring c (SimplicialComplex.proj 0 x)).succ = c x := by
  simp only [boundaryColoring, cons_zero_proj hx, dif_neg hcx, Fin.succ_pred]

/-- The induced colouring of the boundary triangulation is a Sperner colouring. -/
theorem isSpernerColoring_boundary {T : Triangulation (m + 1)}
    {c : (Fin (m + 1 + 1) → ℝ) → Fin (m + 1 + 1)} (hc : IsSpernerColoring T.toComplex c) :
    IsSpernerColoring (T.toComplex.boundary 0) (boundaryColoring c) := by
  intro y i hy hi
  obtain ⟨x, hxv, hx0, rfl⟩ := SimplicialComplex.boundary_vertex_preimage T.toComplex 0 y hy
  have hcx : c x ≠ 0 := hc hxv hx0
  have hxi : x i.succ = 0 := hi
  intro h
  apply hc hxv hxi
  rw [← succ_boundaryColoring hx0 hcx, h]

/-- On the facet `x 0 = 0`, the faces that are panchromatic for the induced colouring are the
faces carrying all the nonzero colours. -/
theorem isPanchromatic_boundary_iff {T : Triangulation (m + 1)}
    {c : (Fin (m + 1 + 1) → ℝ) → Fin (m + 1 + 1)} (hc : IsSpernerColoring T.toComplex c)
    {t : Finset (Fin (m + 1 + 1) → ℝ)} (ht : t ∈ T.toComplex.faces) (ht0 : ∀ x ∈ t, x 0 = 0) :
    IsPanchromatic (boundaryColoring c) (t.image (SimplicialComplex.proj 0)) ↔
      IsAlmostPanchromatic c t 0 := by
  have hvert : ∀ x ∈ t, c x ≠ 0 := fun x hx =>
    hc (T.toComplex.down_closed ht (Finset.singleton_subset_iff.2 hx)
      (Finset.singleton_nonempty x)) (ht0 x hx)
  constructor
  · intro h i hi
    have hi0 : i ≠ 0 := by simpa using hi
    obtain ⟨y, hy, hyi⟩ := h (Set.mem_univ (i.pred hi0))
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    refine ⟨x, Finset.mem_coe.2 hx, ?_⟩
    rw [← succ_boundaryColoring (ht0 x hx) (hvert x hx), hyi, Fin.succ_pred]
  · intro h j _
    obtain ⟨x, hx, hxj⟩ := h (show j.succ ∈ (univ : Set (Fin (m + 1 + 1))) \ {0} by
      simp [Fin.succ_ne_zero])
    have hx' : x ∈ t := Finset.mem_coe.1 hx
    refine ⟨SimplicialComplex.proj 0 x, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx'), ?_⟩
    apply Fin.succ_injective
    rw [succ_boundaryColoring (ht0 x hx') (hvert x hx'), hxj]

/-- **Boundary doors lie on the facet `x 0 = 0`.** A door on a facet `x k = 0` with `k ≠ 0` would
have a vertex of colour `k` there, against the Sperner condition. Conversely a face on `x 0 = 0`
carrying all the nonzero colours has exactly `m + 1` vertices. -/
theorem door_onBoundary_iff {T : Triangulation (m + 1)}
    {c : (Fin (m + 1 + 1) → ℝ) → Fin (m + 1 + 1)} (hc : IsSpernerColoring T.toComplex c)
    {t : Finset (Fin (m + 1 + 1) → ℝ)} (ht : t ∈ T.toComplex.faces) :
    (t.card = m + 1 ∧ IsAlmostPanchromatic c t 0) ∧ Triangulation.OnGeometricBoundary t ↔
      (∀ x ∈ t, x 0 = 0) ∧ IsAlmostPanchromatic c t 0 := by
  constructor
  · rintro ⟨⟨-, halm⟩, k, hk⟩
    refine ⟨?_, halm⟩
    by_cases hk0 : k = 0
    · rw [← hk0]; exact hk
    · exfalso
      obtain ⟨x, hx, hxk⟩ := halm (show k ∈ (univ : Set (Fin (m + 1 + 1))) \ {0} by simp [hk0])
      have hx' : x ∈ t := Finset.mem_coe.1 hx
      exact hc (T.toComplex.down_closed ht (Finset.singleton_subset_iff.2 hx')
        (Finset.singleton_nonempty x)) (hk x hx') hxk
  · rintro ⟨h0, halm⟩
    refine ⟨⟨le_antisymm (Triangulation.card_le_of_hyperplane ht h0) ?_, halm⟩, 0, h0⟩
    have hsurj : Set.SurjOn c ↑t ↑((Finset.univ : Finset (Fin (m + 1 + 1))).erase 0) := by
      intro j hj
      exact halm (by simpa using hj)
    have hle := Finset.card_le_card_of_surjOn c hsurj
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin] at hle
    omega

/-! ### Main theorem -/

/-- A triangulation of the 0-dimensional standard simplex consists of exactly one face:
    the singleton containing the point ![1]. -/
theorem zero_simplex_singleton
    (S : SimplicialComplex ℝ (Fin 1 → ℝ))
    (hS : S.space = stdSimplex ℝ (Fin 1)) :
    S.faces = {{![1]}} := by
  have h1 : (fun _ => 1 : Fin 1 → ℝ) = ![1] := by
    funext i
    simp
  have hsp : S.space = {![1]} := by rw [hS, stdSimplex_unique, h1]
  have key : ∀ s ∈ S.faces, s = {![1]} := by
    intro s hs
    have hsub : ∀ x ∈ s, x = ![1] := fun x hx => by
      have hx' := S.subset_space hs (Finset.mem_coe.2 hx)
      rw [hsp] at hx'
      exact hx'
    obtain ⟨x, hx⟩ := SimplicialComplex.nonempty_of_mem_faces hs
    exact Finset.eq_singleton_iff_unique_mem.2 ⟨hsub x hx ▸ hx, hsub⟩
  ext s
  rw [Set.mem_singleton_iff]
  refine ⟨key s, ?_⟩
  rintro rfl
  have hmem : (![1] : Fin 1 → ℝ) ∈ S.space := by rw [hsp]; rfl
  obtain ⟨s, hs, -⟩ := SimplicialComplex.mem_space_iff.1 hmem
  exact key s hs ▸ hs

/-- **The door-counting step.** If the boundary triangulation on the facet `x 0 = 0`, with the
induced colouring, has an odd number of panchromatic simplices, so has the triangulation. -/
theorem sperner_step {T : Triangulation (m + 1)}
    {c : (Fin (m + 1 + 1) → ℝ) → Fin (m + 1 + 1)} (hc : IsSpernerColoring T.toComplex c)
    (ih : Odd {s ∈ (T.toComplex.boundary 0).faces |
      IsPanchromatic (boundaryColoring c) s}.ncard) :
    Odd {s ∈ T.toComplex.faces | IsPanchromatic c s}.ncard := by
  classical
  -- the finite sets of top simplices and of doors
  obtain ⟨tops, htops⟩ : ∃ tops : Finset (Finset (Fin (m + 1 + 1) → ℝ)),
      ∀ s, s ∈ tops ↔ s ∈ T.toComplex.faces ∧ s.card = m + 1 + 1 :=
    ⟨T.faces_finite.toFinset.filter fun s => s.card = m + 1 + 1, fun s => by simp⟩
  obtain ⟨doors, hdoors⟩ : ∃ doors : Finset (Finset (Fin (m + 1 + 1) → ℝ)),
      ∀ t, t ∈ doors ↔ t ∈ T.toComplex.faces ∧ t.card = m + 1 ∧ IsAlmostPanchromatic c t 0 :=
    ⟨T.faces_finite.toFinset.filter fun t => t.card = m + 1 ∧ IsAlmostPanchromatic c t 0,
      fun t => by simp⟩
  -- count the pairs (top simplex, door inside it) in two ways
  have hcount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun s t : Finset (Fin (m + 1 + 1) → ℝ) => t ⊆ s) (s := tops) (t := doors)
  have hL : (∑ s ∈ tops, (doors.bipartiteAbove (fun s t => t ⊆ s) s).card) % 2 =
      (tops.filter fun s => IsPanchromatic c s).card % 2 := by
    refine sum_mod_two_eq_card_filter _ _ _ fun s hs => ?_
    obtain ⟨hsf, hsc⟩ := (htops s).1 hs
    refine card_doors_mod_two hsc _ fun t => ?_
    rw [Finset.mem_bipartiteAbove, hdoors]
    constructor
    · rintro ⟨⟨-, htc, hta⟩, hts⟩
      exact ⟨⟨hts, fun hst => by have := Finset.card_le_card hst; omega⟩, htc, hta⟩
    · rintro ⟨hts, htc, hta⟩
      exact ⟨⟨T.toComplex.down_closed hsf hts.1 (Finset.card_pos.1 (by omega)), htc, hta⟩,
        hts.1⟩
  have hR : (∑ t ∈ doors, (tops.bipartiteBelow (fun s t => t ⊆ s) t).card) % 2 =
      (doors.filter fun t => Triangulation.OnGeometricBoundary t).card % 2 := by
    refine sum_mod_two_eq_card_filter _ _ _ fun t ht => ?_
    obtain ⟨htf, htc, -⟩ := (hdoors t).1 ht
    have hset : (↑(tops.bipartiteBelow (fun s t => t ⊆ s) t) :
        Set (Finset (Fin (m + 1 + 1) → ℝ))) = T.facetContainers t := by
      ext s
      rw [Finset.mem_coe, Finset.mem_bipartiteBelow, htops]
      constructor
      · rintro ⟨⟨hs, hsc⟩, hts⟩
        exact ⟨hs, hsc, hts, fun hst => by have := Finset.card_le_card hst; omega⟩
      · rintro ⟨hs, hsc, hts⟩
        exact ⟨⟨hs, hsc⟩, hts.1⟩
    have hcard : (tops.bipartiteBelow (fun s t => t ⊆ s) t).card =
        (T.facetContainers t).ncard := by
      rw [← hset, Set.ncard_coe_finset]
    rw [hcard]
    split_ifs with hbd
    · rw [T.boundary_one t htf htc hbd]
    · rw [T.interior_two t htf htc hbd]
  have hpar : (tops.filter fun s => IsPanchromatic c s).card % 2 =
      (doors.filter fun t => Triangulation.OnGeometricBoundary t).card % 2 := by
    rw [← hL, ← hR, hcount]
  -- the panchromatic faces are the panchromatic top simplices
  have hset1 : {s ∈ T.toComplex.faces | IsPanchromatic c s} =
      ↑(tops.filter fun s => IsPanchromatic c s) := by
    ext s
    rw [Finset.mem_coe, Finset.mem_filter, htops]
    exact ⟨fun ⟨hs, hp⟩ => ⟨⟨hs, card_of_isPanchromatic hs hp⟩, hp⟩,
      fun ⟨⟨hs, _⟩, hp⟩ => ⟨hs, hp⟩⟩
  -- the panchromatic faces of the boundary are the projections of the boundary doors
  have hset2 : {s ∈ (T.toComplex.boundary 0).faces | IsPanchromatic (boundaryColoring c) s} =
      (fun t : Finset (Fin (m + 1 + 1) → ℝ) => t.image (SimplicialComplex.proj 0)) ''
        ↑(doors.filter fun t => Triangulation.OnGeometricBoundary t) := by
    ext s'
    constructor
    · rintro ⟨⟨t, ht, ht0, rfl⟩, hpan⟩
      have halm := (isPanchromatic_boundary_iff hc ht ht0).1 hpan
      have hdoor := (door_onBoundary_iff hc ht).2 ⟨ht0, halm⟩
      exact ⟨t, Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨(hdoors t).2 ⟨ht, hdoor.1.1, hdoor.1.2⟩, hdoor.2⟩), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter, hdoors] at ht
      obtain ⟨⟨htf, htc, halm⟩, hbd⟩ := ht
      have h0 := ((door_onBoundary_iff hc htf).1 ⟨⟨htc, halm⟩, hbd⟩).1
      exact ⟨⟨t, htf, h0, rfl⟩, (isPanchromatic_boundary_iff hc htf h0).2 halm⟩
  have hinj : Set.InjOn
      (fun t : Finset (Fin (m + 1 + 1) → ℝ) => t.image (SimplicialComplex.proj 0))
      ↑(doors.filter fun t => Triangulation.OnGeometricBoundary t) := by
    refine (SimplicialComplex.image_proj_injOn 0).mono fun t ht => ?_
    rw [Finset.mem_coe, Finset.mem_filter, hdoors] at ht
    exact ((door_onBoundary_iff hc ht.1.1).1 ⟨ht.1.2, ht.2⟩).1
  rw [hset2, Set.ncard_image_of_injOn hinj, Set.ncard_coe_finset, Nat.odd_iff] at ih
  rw [hset1, Set.ncard_coe_finset, Nat.odd_iff, hpar, ih]

/-- **Strong Sperner's Lemma**: A Sperner triangulation contains an **odd** number of
panchromatic simplices.

The proof is by induction on the dimension. In dimension zero the triangulation is a single
point. The step is `sperner_step`: the boundary complex on the facet `x 0 = 0` is a triangulation
of the standard simplex of one dimension less (`SimplicialComplex.space_boundary`), the induced
colouring `boundaryColoring c` is a Sperner colouring of it, and door counting transfers the
parity. -/
theorem Triangulation.sperner {T : Triangulation m} {c : E → Fin (m + 1)}
    (hc : IsSpernerColoring T.toComplex c) :
    Odd {s ∈ T.toComplex.faces | IsPanchromatic c s}.ncard := by
  induction m with
  | zero =>
    -- Base case: 0-simplex (a single point)
    have h_singleton := zero_simplex_singleton T.toComplex T.space_eq
    have hset : {s ∈ T.toComplex.faces | IsPanchromatic c s} = {{![1]}} := by
      rw [h_singleton]
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl
      intro y _
      exact ⟨![1], by simp, Fin.ext (by have h1 := (c ![1]).isLt; have h2 := y.isLt; omega)⟩
    rw [hset, Set.ncard_singleton]
    exact odd_one
  | succ m ih =>
    let T' : Triangulation m :=
      ⟨T.toComplex.boundary 0, SimplicialComplex.space_boundary T.toComplex 0 T.space_eq,
        SimplicialComplex.boundary_finite T.toComplex 0 T.faces_finite⟩
    exact sperner_step hc (ih (T := T') (isSpernerColoring_boundary hc))

end Geometry
