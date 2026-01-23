/-
Copyright (c) 2025 Kaan Tahti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaan Tahti
-/

import Mathlibb.Triangulation
import Mathlibb.Boundary
import Mathlibb.Adjacency
import Mathlibb.Sperner

/-!
# Sperner's Lemma Formalization

This library provides a formalization of Sperner's lemma, a fundamental result in
combinatorial topology with applications to fixed-point theorems and fair division.

## Structure

* `Mathlibb.Triangulation`: Defines triangulations of the standard simplex with key properties
* `Mathlibb.Boundary`: Defines the boundary of a simplicial complex on coordinate hyperplanes
* `Mathlibb.Adjacency`: Helper lemmas for adjacency properties of simplicial complexes
* `Mathlibb.Sperner`: Proves the strong form of Sperner's lemma

## Main Results

* `Geometry.strong_sperner`: A Sperner-colored triangulation of the standard simplex
  contains an odd number of panchromatic (rainbow) simplices.

## References

* Sperner, E. (1928). "Neuer Beweis für die Invarianz der Dimensionszahl und des Gebietes"
-/
