/-
Copyright (c) 2025 Sol Manai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sol Manai
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Boundary of simplicial complexes

This file defines the boundary of a simplicial complex restricted to a coordinate hyperplane.

## Main definitions

* `SimplicialComplex.boundary`: The boundary of a simplicial complex on the k-th coordinate
  hyperplane
* `proj`: The projection removing coordinate k
* `projLinear`: The linear map version of proj

## Main results

* `proj_injective_on_hyperplane`: The projection removing coordinate k is injective on the
  hyperplane {x | x k = 0}
* `space_boundary`: The space of the boundary complex equals the lower-dimensional standard simplex
* `boundary_finite`: The boundary of a finite complex is finite

## Implementation notes

The boundary construction projects faces lying on a coordinate hyperplane onto a
lower-dimensional simplicial complex. This is used in the inductive proof of Sperner's lemma.

## References

* [Sperner, E. "Neuer Beweis für die Invarianz der Dimensionszahl und des Gebietes"]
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
  funext i
  rcases eq_or_ne i k with hi | hi
  · rw [hi]
    exact hx.trans hy.symm
  · -- i ≠ k, so i = k.succAbove j for some j; use congr_fun h j.
    obtain ⟨j, hj⟩ : ∃ j, k.succAbove j = i := Fin.exists_succAbove_eq hi
    have hcomp := congr_fun h j
    simp only [proj, Function.comp_apply] at hcomp
    rw [← hj]
    exact hcomp

/-- The projection onto a coordinate hyperplane preserves affine independence for points
    lying in that hyperplane. This is because the projection is a linear bijection when
    restricted to the hyperplane. -/
theorem proj_preserves_affine_independence
    (k : Fin (m + 1))
    (s : Finset (Fin (m + 1) → ℝ))
    (hs_indep : AffineIndependent ℝ (Subtype.val : s → Fin (m + 1) → ℝ))
    (hs_hyp : ∀ x ∈ s, x k = 0) :
    AffineIndependent ℝ (Subtype.val : (s.image (proj k)) → Fin m → ℝ) := by
  classical
  -- proj k (as a linear map) is injective on the hyperplane subspace.
  have hinj_hyp : Set.InjOn (projLinear k) {v : Fin (m + 1) → ℝ | v k = 0} :=
    fun v hv w hw heq => proj_injective_on_hyperplane k hv hw heq
  -- proj k is also injective on s, since s lies in the hyperplane.
  have hinj_on : Set.InjOn (proj k) (s : Set (Fin (m + 1) → ℝ)) := fun _ hx _ hy =>
    proj_injective_on_hyperplane k (hs_hyp _ hx) (hs_hyp _ hy)
  -- The parametrization q : s → Fin m → ℝ obtained by composing Subtype.val with proj k.
  let q : s → Fin m → ℝ := fun x => proj k x.val
  have hq_inj : Function.Injective q := fun x y heq =>
    Subtype.ext (hinj_on x.2 y.2 heq)
  -- Step A: q is affinely independent.
  have hq_indep : AffineIndependent ℝ q := by
    rcases s.eq_empty_or_nonempty with hempty | ⟨p₀_val, hp₀_val⟩
    · -- Empty s: q has empty subtype as domain, vacuously affinely independent.
      subst hempty
      exact affineIndependent_of_subsingleton ℝ _
    · -- Non-empty s: pick a base point and reduce to linear independence of vsub differences.
      let p₀ : s := ⟨p₀_val, hp₀_val⟩
      rw [affineIndependent_iff_linearIndependent_vsub ℝ q p₀]
      have h_orig := (affineIndependent_iff_linearIndependent_vsub ℝ
        (Subtype.val : s → Fin (m + 1) → ℝ) p₀).mp hs_indep
      -- The vsub family for q equals projLinear k applied to the original vsub family.
      have h_funext : (fun i : {x : s // x ≠ p₀} => q i.val -ᵥ q p₀) =
          (fun i : {x : s // x ≠ p₀} =>
            projLinear k ((i.val.val : Fin (m + 1) → ℝ) -ᵥ p₀.val)) := by
        funext i j
        simp [q, projLinear, proj, vsub_eq_sub, Pi.sub_apply]
      rw [h_funext]
      -- Apply LinearIndependent.map_injOn with projLinear k.
      apply h_orig.map_injOn (projLinear k)
      -- Reduce the span-injectivity to hyperplane-injectivity via Set.InjOn.mono.
      apply hinj_hyp.mono
      -- span ⊆ hyperplane: prove by induction on span membership.
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨i, rfl⟩ := hv
        show ((i.val.val : Fin (m + 1) → ℝ) -ᵥ p₀.val) k = 0
        simp [vsub_eq_sub, hs_hyp _ i.val.2, hs_hyp _ p₀.2]
      | zero => rfl
      | add x y _ _ hx hy =>
        -- hx, hy carry set-membership; coerce to plain equations for simp.
        have hx' : x k = 0 := hx
        have hy' : y k = 0 := hy
        show (x + y) k = 0
        simp [Pi.add_apply, hx', hy']
      | smul c x _ hx =>
        have hx' : x k = 0 := hx
        show (c • x) k = 0
        simp [Pi.smul_apply, hx']
  -- Step B: lift hq_indep to the goal via the bijection (s.image (proj k) ≃ Set.range q).
  have h_range : Set.range q = ((s.image (proj k) : Finset _) : Set (Fin m → ℝ)) := by
    ext y
    simp only [Set.mem_range, Finset.coe_image, Set.mem_image, q, Finset.mem_coe]
    exact ⟨fun ⟨⟨x, hx⟩, hxy⟩ => ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ => ⟨⟨x, hx⟩, hxy⟩⟩
  have h_set_indep : AffineIndependent ℝ
      (fun x : (((s.image (proj k) : Finset _) : Set (Fin m → ℝ))) => (x : Fin m → ℝ)) := by
    rw [← h_range]
    exact hq_indep.range
  exact h_set_indep

/-- The boundary of a simplicial complex on a coordinate hyperplane. -/
def boundary (S : SimplicialComplex ℝ (Fin (m + 1) → ℝ)) (k : Fin (m + 1)) :
    SimplicialComplex ℝ (Fin m → ℝ) where
  faces := {s' | ∃ s ∈ S.faces, (∀ x ∈ s, x k = 0) ∧ s' = s.image (proj k)}
  empty_notMem := by
    intro h
    obtain ⟨s, hs, _, hempty⟩ := h
    have hs_empty : s = ∅ := Finset.image_eq_empty.mp hempty.symm
    exact S.empty_notMem (hs_empty ▸ hs)
  indep := by
    intro s' hs'
    obtain ⟨s, hs, hk, rfl⟩ := hs'
    exact proj_preserves_affine_independence k s (S.indep hs) hk
  down_closed := by
    intro s' t' hs' hts' ht_nonempty
    -- `hs' : s' ∈ {s' | ∃ s ∈ S.faces, ... ∧ s' = s.image (proj k)}`
    change ∃ s ∈ S.faces, (∀ x ∈ s, x k = 0) ∧ s' = s.image (proj k) at hs'
    -- After destructure, target `s'` is replaced by `s.image (proj k)`.
    obtain ⟨s, hs, hk, rfl⟩ := hs'
    -- We need to exhibit some `u ∈ S.faces` lying in the hyperplane with `t' = u.image (proj k)`.
    -- Take u := preimage of t' under proj k inside s.
    refine ⟨s.filter (fun x => proj k x ∈ t'), ?_, ?_, ?_⟩
    · -- u ∈ S.faces, by down_closed applied to s with the filter inclusion + nonempty
      apply S.down_closed hs (Finset.filter_subset _ _)
      -- u.Nonempty
      obtain ⟨y, hy⟩ := ht_nonempty
      obtain ⟨x, hx_s, hxv⟩ := Finset.mem_image.mp (hts' hy)
      exact ⟨x, Finset.mem_filter.mpr ⟨hx_s, hxv ▸ hy⟩⟩
    · -- ∀ x ∈ u, x k = 0
      intro x hx
      exact hk x (Finset.mem_filter.mp hx).1
    · -- t' = u.image (proj k)
      ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hy
        obtain ⟨x, hx_s, rfl⟩ := Finset.mem_image.mp (hts' hy)
        exact ⟨x, ⟨hx_s, hy⟩, rfl⟩
      · rintro ⟨x, ⟨_, hx_in_t'⟩, rfl⟩
        exact hx_in_t'
  inter_subset_convexHull := by
    intro s' t' hs' ht'
    change ∃ s ∈ S.faces, (∀ x ∈ s, x k = 0) ∧ s' = s.image (proj k) at hs'
    change ∃ s ∈ S.faces, (∀ x ∈ s, x k = 0) ∧ t' = s.image (proj k) at ht'
    obtain ⟨s, hs, hsk, rfl⟩ := hs'
    obtain ⟨t, ht, htk, rfl⟩ := ht'
    -- Convexity of the hyperplane {x | x k = 0}: kernel of a coordinate projection.
    have h_conv_hyp : Convex ℝ {x : Fin (m + 1) → ℝ | x k = 0} := by
      intro x hx y hy a b _ _ _
      simp only [Set.mem_setOf_eq] at hx hy
      show (a • x + b • y) k = 0
      simp [Pi.add_apply, Pi.smul_apply, hx, hy]
    -- s, t ⊆ hyperplane, hence their convex hulls also lie in the hyperplane.
    have hs_sub : (↑s : Set (Fin (m + 1) → ℝ)) ⊆ {x : Fin (m + 1) → ℝ | x k = 0} :=
      fun x hx => hsk x (Finset.mem_coe.mp hx)
    have ht_sub : (↑t : Set (Fin (m + 1) → ℝ)) ⊆ {x : Fin (m + 1) → ℝ | x k = 0} :=
      fun x hx => htk x (Finset.mem_coe.mp hx)
    have h_hull_s : convexHull ℝ (↑s : Set (Fin (m + 1) → ℝ)) ⊆ {x : Fin (m + 1) → ℝ | x k = 0} :=
      convexHull_min hs_sub h_conv_hyp
    have h_hull_t : convexHull ℝ (↑t : Set (Fin (m + 1) → ℝ)) ⊆ {x : Fin (m + 1) → ℝ | x k = 0} :=
      convexHull_min ht_sub h_conv_hyp
    -- proj k is injective on the union convexHull ↑s ∪ convexHull ↑t (subset of hyperplane).
    have h_inj_hull : Set.InjOn (proj k) (convexHull ℝ (↑s : Set _) ∪ convexHull ℝ (↑t : Set _)) :=
      (proj_injective_on_hyperplane k).mono (Set.union_subset h_hull_s h_hull_t)
    -- proj k is also injective on ↑s ∪ ↑t (Set union of Finset coercions).
    have h_inj_st : Set.InjOn (proj k) ((↑s : Set _) ∪ (↑t : Set _)) := by
      apply (proj_injective_on_hyperplane k).mono
      intro x hx
      cases hx with
      | inl hxs => exact hsk x (Finset.mem_coe.mp hxs)
      | inr hxt => exact htk x (Finset.mem_coe.mp hxt)
    -- proj k is linear directly (not just via projLinear). This avoids the FunLike
    -- coercion mismatch when applying `IsLinearMap.image_convexHull`.
    have h_proj_lin : IsLinearMap ℝ (proj k) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    -- Step 1: rewrite the goal LHS so we can apply S.inter_subset_convexHull through `proj k '' _`.
    have h_lhs_eq : convexHull ℝ (↑(s.image (proj k)) : Set _) ∩
                    convexHull ℝ (↑(t.image (proj k)) : Set _) =
                    proj k '' (convexHull ℝ (↑s : Set _) ∩ convexHull ℝ (↑t : Set _)) := by
      rw [Finset.coe_image, Finset.coe_image]
      rw [← h_proj_lin.image_convexHull, ← h_proj_lin.image_convexHull]
      exact (h_inj_hull.image_inter Set.subset_union_left Set.subset_union_right).symm
    rw [h_lhs_eq]
    -- Step 2: chain through S.inter_subset_convexHull and unfold the RHS shape.
    calc proj k '' (convexHull ℝ (↑s : Set _) ∩ convexHull ℝ (↑t : Set _))
        ⊆ proj k '' convexHull ℝ ((↑s : Set _) ∩ ↑t) :=
          Set.image_mono (S.inter_subset_convexHull hs ht)
      _ = convexHull ℝ (proj k '' ((↑s : Set _) ∩ ↑t)) :=
          h_proj_lin.image_convexHull _
      _ = convexHull ℝ (proj k '' (↑s : Set _) ∩ proj k '' ↑t) := by
          rw [h_inj_st.image_inter Set.subset_union_left Set.subset_union_right]
      _ = convexHull ℝ ((↑(s.image (proj k)) : Set _) ∩ ↑(t.image (proj k))) := by
          rw [← Finset.coe_image, ← Finset.coe_image]

/-- Vertices of the boundary are vertices of the original complex lying in the hyperplane.

    Note: rewritten for Mathlib's current `vertices` definition
    (`{v | {v} ∈ K.faces}`); the previous proof targeted an older definition. -/
theorem boundary_vertices_subset (S : SimplicialComplex ℝ (Fin (m + 1) → ℝ)) (k : Fin (m + 1)) :
    (S.boundary k).vertices ⊆ S.vertices.image (proj k) := by
  intro v hv
  -- `hv : v ∈ (S.boundary k).vertices` ⇒ `{v} ∈ (S.boundary k).faces`.
  -- Unfolding boundary.faces gives the existential.
  have hv_face : {v} ∈ (S.boundary k).faces := hv
  obtain ⟨s, hs, hk, hv_eq⟩ := hv_face
  -- `hv_eq : {v} = s.image (proj k)`, so `v ∈ s.image (proj k)`.
  have hv_in_img : v ∈ s.image (proj k) := hv_eq ▸ Finset.mem_singleton.mpr rfl
  obtain ⟨x, hx_s, hxv⟩ := Finset.mem_image.mp hv_in_img
  -- `x ∈ s` and `{x} ⊆ s` is a nonempty subset, so `{x} ∈ S.faces`, i.e. `x ∈ S.vertices`.
  refine ⟨x, ?_, hxv⟩
  exact S.down_closed hs (Finset.singleton_subset_iff.mpr hx_s) (Finset.singleton_nonempty x)

/-- A boundary vertex is the projection of a vertex in the hyperplane.

    Note: rewritten for Mathlib's current `vertices` definition. -/
theorem boundary_vertex_preimage (S : SimplicialComplex ℝ (Fin (m + 1) → ℝ)) (k : Fin (m + 1))
    (v : Fin m → ℝ) (hv : v ∈ (S.boundary k).vertices) :
    ∃ x ∈ S.vertices, x k = 0 ∧ proj k x = v := by
  have hv_face : {v} ∈ (S.boundary k).faces := hv
  obtain ⟨s, hs, hk, hv_eq⟩ := hv_face
  have hv_in_img : v ∈ s.image (proj k) := hv_eq ▸ Finset.mem_singleton.mpr rfl
  obtain ⟨x, hx_s, hxv⟩ := Finset.mem_image.mp hv_in_img
  refine ⟨x, ?_, hk x hx_s, hxv⟩
  exact S.down_closed hs (Finset.singleton_subset_iff.mpr hx_s) (Finset.singleton_nonempty x)

/-- The space of the boundary complex equals the lower-dimensional standard simplex.
    The projection maps the k-th face of the standard simplex (where xₖ = 0) onto
    the (m-1)-dimensional standard simplex.

    Status note (from rigor pass): this theorem as currently stated may be too weak.
    The forward inclusion `(S.boundary k).space ⊆ stdSimplex ℝ (Fin m)` follows from
    `S.space = stdSimplex (Fin (m+1))` alone (it's a consequence of convex-hull and
    coordinate manipulation, similar to the `inter_subset_convexHull` proof above).
    The reverse inclusion `stdSimplex ℝ (Fin m) ⊆ (S.boundary k).space` appears to
    require the additional hypothesis that `S` triangulates the standard simplex
    (i.e., a `Triangulation` structure, not just any `SimplicialComplex` with the
    right space): given `v ∈ stdSimplex (Fin m)`, the lift `v_lift` with `(v_lift) k = 0`
    lives in `S.space`, but the face containing it need not lie on the hyperplane
    unless the complex is actually triangulating the simplex.

    Suggested next step: either add a `Triangulation` hypothesis (the user's
    `Mathlibb/Triangulation.lean` already declares such a structure), or split this
    theorem into two — the unconditional ⊆ direction and the triangulation-conditional ⊇.
    -/
theorem space_boundary (S : SimplicialComplex ℝ (Fin (m + 1) → ℝ)) (k : Fin (m + 1))
    (hS : S.space = stdSimplex ℝ (Fin (m + 1))) :
    (S.boundary k).space = stdSimplex ℝ (Fin m) := by
  sorry

/-- The boundary of a finite complex is finite. -/
theorem boundary_finite (S : SimplicialComplex ℝ (Fin (m + 1) → ℝ)) (k : Fin (m + 1))
    (hSfin : S.faces.Finite) : (S.boundary k).faces.Finite := by
  apply Set.Finite.subset (hSfin.image (fun s => s.image (proj k)))
  intro s' hs'
  rcases hs' with ⟨s, hs, _, rfl⟩
  exact ⟨s, hs, rfl⟩

end Geometry.SimplicialComplex
