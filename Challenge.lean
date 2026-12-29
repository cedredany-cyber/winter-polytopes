module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Labelled reconstruction from edge lengths and normal-cone masses

Daniel Kanaan, Hexagon 2612.08003v1, Theorems 1 and 2. Two given realisations
use the same labels. In 3D their defect at each label is determined by the
incident planar face angles. Equal edge lengths and defects for the same graph
give a Euclidean isometry respecting the labels. Reflections are allowed.
In arbitrary finite dimensions Gaussian masses replace defects. All labelled
distances agree, and there is exactly one affine isometry between the affine
spans taking each label to its prescribed image. The data are assumed realisable.

The definitions in OMA.S_mo_466455 below adapt Open Math Agents, statements/mo-466455.lean,
blob f05d99abaa60b8ff6b47c9acac3cb317d3905dbb, Apache-2.0. Imports, visibility
and docstrings were changed. See THIRD-PARTY.md, NOTICE and Formal/LICENSE-OMA.txt.
-/

@[expose] public section
namespace OMA.S_mo_466455

open scoped BigOperators

/-- Euclidean three-space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The list enumerates the distinct extreme points of a full-dimensional convex hull. -/
def HasVertices {n : ℕ} (v : Fin n → Space) : Prop :=
  Function.Injective v ∧ (interior (convexHull ℝ (Set.range v))).Nonempty ∧
    (convexHull ℝ (Set.range v)).extremePoints ℝ = Set.range v

/-- The labels in F are exactly those on a common supporting plane. -/
def Face {n : ℕ} (v : Fin n → Space) (F : Finset (Fin n)) : Prop :=
  ∃ (u : Space) (b : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (v i) ≤ b ∧ (i ∈ F ↔ inner ℝ u (v i) = b)

/-- A two-vertex exposed face. -/
def Edge {n : ℕ} (v : Fin n → Space) (i j : Fin n) : Prop :=
  i ≠ j ∧ Face v {i, j}

/-- An exposed face of affine dimension two. -/
def Facet {n : ℕ} (v : Fin n → Space) (F : Finset (Fin n)) : Prop :=
  Face v F ∧ Module.finrank ℝ (affineSpan ℝ (v '' (F : Set (Fin n)))).direction = 2

/-- Two pi minus the sum of incident facet angles. The order j < k counts each pair once. -/
noncomputable def angularDefect {n : ℕ} (v : Fin n → Space) (i : Fin n) : ℝ := by
  classical
  exact 2 * Real.pi - ∑ F : Finset (Fin n),
    if i ∈ F ∧ Facet v F then
      ∑ j : Fin n, ∑ k : Fin n,
        if j < k ∧ j ∈ F ∧ k ∈ F ∧ Edge v i j ∧ Edge v i k then
          InnerProductGeometry.angle (v j - v i) (v k - v i)
        else 0
    else 0

end OMA.S_mo_466455

open Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section

namespace WinterEndpoint
variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex hull of the labelled points. -/
def poly (P : V → E) := convexHull ℝ (range P)

/-- The supporting functional attains its maximum exactly on the segment.
This includes the entire segment in dimension one. -/
def IsEdge (P : V → E) (i j : V) :=
  i ≠ j ∧ ∃ x : E, ∃ c : ℝ, (∀ y ∈ poly P, ⟪y,x⟫ ≤ c) ∧
    {y ∈ poly P | ⟪y,x⟫ = c} = segment ℝ (P i) (P j)

/-- Directions for which p maximises the linear functional on C. -/
def normalCone (C : Set E) (p : E) := {x | ∀ q ∈ C, ⟪q-p,x⟫ ≤ 0}

variable [Fintype V] [Nonempty V]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Probability of the closed outer normal cone for a standard ambient Gaussian. -/
def angle (P : V → E) (i : V) := (stdGaussian E).real (normalCone (poly P) (P i))

end WinterEndpoint

namespace WinterAppui
variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A labelled point in the affine span of the given family. -/
def affinePt (P : V → E) (i : V) : affineSpan ℝ (range P) :=
  ⟨P i,mem_affineSpan ℝ (mem_range_self i)⟩

end WinterAppui

namespace WinterReconstruction
open OMA.S_mo_466455 WinterEndpoint WinterAppui

variable {n : ℕ} {v w : Fin n → Space}

/-- At every 3D vertex the defect equals four pi times its Gaussian normal-cone mass. -/
theorem defect_probability (p : HasVertices v) (i : Fin n) :
    angularDefect v i = 4 * Real.pi * angle v i := by
  sorry

/-- The prescribed vertex correspondence extends to an ambient isometry in 3D. -/
theorem labelled (p : HasVertices v) (q : HasVertices w)
    (edges : ∀ i j, Edge v i j ↔ Edge w i j)
    (len : ∀ i j, Edge v i j → dist (v i) (v j) = dist (w i) (w j))
    (ang : ∀ i, angularDefect v i = angularDefect w i) :
    ∃ e : Space ≃ᵢ Space, (∀ i, e (v i) = w i) ∧
        e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w) := by
  sorry

variable {V E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : V → E} {Q : V → F}
    [Nonempty V]

/-- Equality of the distance tables and uniqueness on the affine spans
for the prescribed labels in possibly different ambient dimensions. -/
theorem all_dimensions_affine [Fintype V] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F]
    (iP : Function.Injective P) (iQ : Function.Injective Q)
    (eP : (convexHull ℝ (range P)).extremePoints ℝ = range P)
    (eQ : (convexHull ℝ (range Q)).extremePoints ℝ = range Q)
    (edges : ∀ i j, IsEdge P i j ↔ IsEdge Q i j)
    (len : ∀ i j, IsEdge P i j → dist (P i) (P j) = dist (Q i) (Q j))
    (ang : ∀ i, angle P i = angle Q i) :
    (∀ i j, dist (P i) (P j) = dist (Q i) (Q j)) ∧
    ∃! T : affineSpan ℝ (range P) ≃ᵃⁱ[ℝ] affineSpan ℝ (range Q),
      ∀ i, T (affinePt P i) = affinePt Q i := by
  sorry

end WinterReconstruction
