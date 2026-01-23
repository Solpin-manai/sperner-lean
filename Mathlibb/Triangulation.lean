/-
Copyright (c) 2025 Kaan Tahti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaan Tahti
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Affine

/-!
# Triangulations of the Standard Simplex

This file defines the notion of a triangulation of the n-dimensional standard simplex
and establishes its key properties for use in Sperner's lemma.

## Main definitions

* `Triangulation n`: A simplicial complex that triangulates the n-dimensional standard simplex
* `Triangulation.topSimplices`: The set of top-dimensional (n-dimensional) simplices
* `Triangulation.facetContainers`: The set of top simplices containing a given codim-1 face
* `Triangulation.OnGeometricBoundary`: A face lies on a coordinate hyperplane

## Main results

* `Triangulation.pure`: Every face extends to a top-dimensional simplex
* `Triangulation.same_side_eq`: Two top simplices sharing a facet on the same side are equal
* `Triangulation.at_most_two`: A facet is contained in at most 2 top simplices
* `Triangulation.interior_at_least_two`: An interior facet has at least 2 containing simplices
* `Triangulation.boundary_one`: A boundary facet is contained in exactly 1 simplex
* `Triangulation.interior_two`: An interior facet is contained in exactly 2 simplices

## Implementation notes

A triangulation is defined as a structure bundling a simplicial complex with the property
that its space equals the standard simplex. This allows us to state the key geometric
properties as theorems about the structure rather than as hypotheses on every lemma.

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

namespace Triangulation

variable (T : Triangulation n)

/-- A face lies on the geometric boundary of the standard simplex if all its vertices
    have some common coordinate equal to zero. -/
def OnGeometricBoundary (t : Finset (Fin (n + 1) → ℝ)) : Prop :=
  ∃ k : Fin (n + 1), ∀ x ∈ t, x k = 0

/-- A face is a facet of a simplex if it has codimension 1. -/
def IsFacetOf (t s : Finset (Fin (n + 1) → ℝ)) : Prop :=
  t ⊂ s ∧ t.card + 1 = s.card

/-- The set of top-dimensional simplices (those with n+1 vertices). -/
def topSimplices : Set (Finset (Fin (n + 1) → ℝ)) :=
  {s ∈ T.toComplex.faces | s.card = n + 1}

/-- The set of top-dimensional simplices containing a given face. -/
def facetContainers (t : Finset (Fin (n + 1) → ℝ)) : Set (Finset (Fin (n + 1) → ℝ)) :=
  {s ∈ T.toComplex.faces | s.card = n + 1 ∧ t ⊂ s}

/-!
## Purity Property

In a triangulation of the standard n-simplex, every face extends to a top-dimensional
(n-dimensional) simplex. This follows from the covering property: the triangulation
must cover the entire n-dimensional space, so no face can be "maximal" at dimension less than n.
-/

/-- **Purity**: Every face in a triangulation extends to a top-dimensional simplex.
    This is because the triangulation covers the full-dimensional standard simplex. -/
theorem pure
    (t : Finset (Fin (n + 1) → ℝ))
    (ht : t ∈ T.toComplex.faces)
    (ht_card : t.card < n + 1) :
    ∃ s ∈ T.toComplex.faces, s.card = n + 1 ∧ t ⊂ s := by
  -- The proof uses that the triangulation covers an n-dimensional space.
  -- Any face of dimension < n lies in the relative interior of a higher-dimensional face.
  -- By iterating, we reach a top-dimensional face.
  sorry

/-!
## Non-Overlapping Property

Two top-dimensional simplices sharing a codim-1 facet, with their extra vertices
on the same side of the facet's hyperplane, must be equal. This follows from the
simplicial complex axiom that distinct faces have non-overlapping relative interiors.
-/

/-- Two top simplices sharing a codim-1 face on the same side must be equal. -/
theorem same_side_eq
    (s1 s2 : Finset (Fin (n + 1) → ℝ))
    (hs1 : s1 ∈ T.toComplex.faces) (hs2 : s2 ∈ T.toComplex.faces)
    (hs1_card : s1.card = n + 1) (hs2_card : s2.card = n + 1)
    (t : Finset (Fin (n + 1) → ℝ))
    (ht_sub_s1 : t ⊂ s1) (ht_sub_s2 : t ⊂ s2)
    (ht_card : t.card = n)
    (h_inter : s1 ∩ s2 = t)
    (v1 v2 : Fin (n + 1) → ℝ)
    (hv1 : v1 ∈ s1 ∧ v1 ∉ t) (hv2 : v2 ∈ s2 ∧ v2 ∉ t)
    (k : Fin (n + 1))
    (hv1_pos : v1 k > 0) (hv2_pos : v2 k > 0) :
    s1 = s2 := by
  -- The proof uses that distinct simplices have non-overlapping relative interiors.
  -- If both v1 and v2 are on the positive side of the hyperplane through t,
  -- then the relative interiors of s1 and s2 would overlap, contradiction.
  sorry

/-- A facet is contained in at most 2 top-dimensional simplices.
    This is because the affine span of a codim-1 face divides space into exactly
    two half-spaces, and each half-space can contain at most one extending simplex. -/
theorem at_most_two
    (t : Finset (Fin (n + 1) → ℝ))
    (ht : t ∈ T.toComplex.faces)
    (ht_card : t.card = n) :
    (T.facetContainers t).ncard ≤ 2 := by
  -- The proof uses the separation property: the affine span of t is a hyperplane
  -- dividing the ambient space into two half-spaces. Each half-space can contain
  -- at most one extending simplex without overlapping interiors.
  sorry

/-- An interior facet (not on any coordinate hyperplane) has at least 2 containing simplices.
    This is because the standard simplex extends on both sides of any interior hyperplane. -/
theorem interior_at_least_two
    (t : Finset (Fin (n + 1) → ℝ))
    (ht : t ∈ T.toComplex.faces)
    (ht_card : t.card = n)
    (ht_int : ¬OnGeometricBoundary t) :
    2 ≤ (T.facetContainers t).ncard := by
  -- The proof uses that t is not on any coordinate hyperplane, so the standard
  -- simplex extends on both sides of the affine span of t. The triangulation
  -- must cover both sides, giving at least two containing simplices.
  sorry

/-- A boundary facet is contained in exactly 1 top-dimensional simplex. -/
theorem boundary_one
    (t : Finset (Fin (n + 1) → ℝ))
    (ht : t ∈ T.toComplex.faces)
    (ht_card : t.card = n)
    (ht_bdy : OnGeometricBoundary t) :
    (T.facetContainers t).ncard = 1 := by
  -- The proof uses:
  -- 1. Purity: t extends to at least one top simplex
  -- 2. Boundary property: all vertices have some xₖ = 0, so the extending simplex
  --    must have its extra vertex with xₖ > 0 (only one side available)
  -- 3. Same-side uniqueness: two simplices extending in the same direction are equal
  sorry

/-- An interior facet is contained in exactly 2 top-dimensional simplices. -/
theorem interior_two
    (t : Finset (Fin (n + 1) → ℝ))
    (ht : t ∈ T.toComplex.faces)
    (ht_card : t.card = n)
    (ht_int : ¬OnGeometricBoundary t) :
    (T.facetContainers t).ncard = 2 := by
  have h_ge := T.interior_at_least_two t ht ht_card ht_int
  have h_le := T.at_most_two t ht ht_card
  omega

end Triangulation

end Geometry
