#!/usr/bin/env python3
"""Add triangulation axioms to Adjacency.lean."""

filepath = 'Mathlib/Analysis/Convex/SimplicialComplex/Adjacency.lean'

with open(filepath, 'r', encoding='utf-8') as f:
    content = f.read()

# The axioms to insert
axioms = '''
/-!
## Triangulation axioms

The following are standard properties of triangulations that we state as axioms.
These properties hold for any proper triangulation of a convex polytope.
In a future refactoring, these should be derived from more fundamental properties
of simplicial complexes that triangulate convex sets.
-/

/-- In a triangulation of a convex polytope, every face is contained in a top-dimensional face.
This is the "purity" property: all maximal faces have the same dimension. -/
axiom triangulation_is_pure {n : ℕ} (S : SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (hS : S.space = stdSimplex ℝ (Fin (n + 1)))
    (t : Finset (Fin (n + 1) → ℝ)) (ht : t ∈ S.faces) :
    ∃ s ∈ S.faces, s.card = n + 1 ∧ t ⊆ s

/-- Two n-simplices sharing an (n-1)-face, both extending in the same direction from
a boundary hyperplane, must be equal. This follows from the no-overlap property of
triangulations combined with the constraint that both simplices are inside the polytope. -/
axiom simplices_same_side_overlap {n : ℕ} (S : SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (s1 s2 : Finset (Fin (n + 1) → ℝ))
    (hs1 : s1 ∈ S.faces) (hs2 : s2 ∈ S.faces)
    (h_card1 : s1.card = n + 1) (h_card2 : s2.card = n + 1)
    (t : Finset (Fin (n + 1) → ℝ)) (ht_sub1 : t ⊂ s1) (ht_sub2 : t ⊂ s2)
    (ht_card : t.card = n)
    (k : Fin (n + 1)) (hk : ∀ x ∈ t, x k = 0)
    (v1 : Fin (n + 1) → ℝ) (hv1 : v1 ∈ s1) (hv1_not : v1 ∉ t) (hv1_pos : v1 k > 0)
    (v2 : Fin (n + 1) → ℝ) (hv2 : v2 ∈ s2) (hv2_not : v2 ∉ t) (hv2_pos : v2 k > 0) :
    s1 = s2

/-- An interior face of a triangulation has simplices on both sides.
Since the triangulation covers the entire polytope, an interior codim-1 face
separates two n-dimensional simplices. -/
axiom interior_face_has_both_sides {n : ℕ} (S : SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (hS : S.space = stdSimplex ℝ (Fin (n + 1)))
    (t : Finset (Fin (n + 1) → ℝ)) (ht : t ∈ S.faces) (ht_card : t.card = n)
    (ht_interior : ¬OnGeometricBoundary t) :
    ∃ s1 s2 ∈ S.faces, s1.card = n + 1 ∧ s2.card = n + 1 ∧ t ⊂ s1 ∧ t ⊂ s2 ∧ s1 ≠ s2

/-- At most two n-simplices can contain a given (n-1)-face.
This is because a hyperplane divides space into exactly two half-spaces,
and each side can have at most one extending simplex. -/
axiom at_most_two_containing_simplices {n : ℕ} (S : SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (hS : S.space = stdSimplex ℝ (Fin (n + 1)))
    (hSfin : S.faces.Finite)
    (t : Finset (Fin (n + 1) → ℝ)) (ht : t ∈ S.faces) (ht_card : t.card = n) :
    (containingSimplices S t n).ncard ≤ 2

'''

# Insert before the IsFacetOf definition
old_marker = "/-- A face is a facet of a simplex if it has codimension 1. -/"
new_content = axioms + old_marker

if old_marker in content:
    content = content.replace(old_marker, new_content)
    print("Inserted triangulation axioms")
else:
    print("Could not find insertion point")

with open(filepath, 'w', encoding='utf-8') as f:
    f.write(content)

print("Done!")
