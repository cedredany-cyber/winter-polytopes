module
/- Lean module port of Daniel Kanaan, Winter supplement 1.0.0.
   Imports and visibility changed for Lean 4.36.0. -/
public import Formal.Lean.WinterGram

@[expose] public section
open Set
noncomputable section
namespace WinterFaces
set_option maxHeartbeats 850000

variable {W : Type} [AddCommGroup W] [Module ℝ W]
abbrev Form (W : Type) [AddCommGroup W] [Module ℝ W] := W →ₗ[ℝ] W →ₗ[ℝ] ℝ
def vanishes (B : Form W) (S : Submodule ℝ W) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, B x y = 0

theorem on_generators (B : Form W) (s : Set W)
    (test : ∀ x ∈ s, ∀ y ∈ s, B x y = 0) : vanishes B (Submodule.span ℝ s) := by
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact test x hx y hy
    | zero => simp
    | add z t _ _ ha hb => rw [map_add,ha,hb,zero_add]
    | smul a z _ h => rw [map_smul,h,smul_zero]
  | zero => simp
  | add z t _ _ ha hb => rw [map_add,LinearMap.add_apply,ha,hb,zero_add]
  | smul a z _ h => rw [map_smul,LinearMap.smul_apply,h,smul_zero]

/-- At each polygon the first relation is the edgewise velocity
decomposition. The second is the collection of weak boundary tests. -/
structure Polygon (B : Form W) (S : Submodule ℝ W) where
  n : ℕ
  edge : ℕ → W
  omega : ℕ → ℝ
  area : W → W → ℝ
  mass : ℕ → ℝ
  generate : S = Submodule.span ℝ {x | ∃ i < n, edge i = x}
  eq : ∀ i < n, ∀ j < n, B (edge i) (edge j) =
    (omega i - omega j) * area (edge i) (edge j)
  pos : ∀ i, i+1 < n → 0 < mass i
  gap : ℝ
  test : ∀ i, i+1 < n → ∃ A : ℝ, ∀ t : ℝ,
      0 ≤ gap + 2*t*(mass i * (omega (i+1)-omega i)) + t^2*A

theorem polarization (v A : ℝ) (h : ∀ t : ℝ, 0 ≤ 2*t*v + t^2*A) : v = 0 := by
  have large (u : ℝ) (hu : 0 < u) (test : ∀ t : ℝ, 0 ≤ 2*t*u + t^2*A) : False := by
    have d := test (-u/(|A|+1))
    have p : 0 < |A|+1 := by linarith [abs_nonneg A]
    field_simp at d
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self A) (sq_nonneg u),
      mul_nonneg (sq_nonneg u) (abs_nonneg A),sq_pos_of_pos hu]
  rcases lt_trichotomy v 0 with a|a|a
  · exact (large (-v) (neg_pos.mpr a) (fun t => by nlinarith [h (-t)])).elim
  · exact a
  · exact (large _ a h).elim

theorem polygon (B : Form W) (S : Submodule ℝ W) (p : Polygon B S) (zero : p.gap = 0) :
    vanishes B S := by
  have rot (i : ℕ) (hi : i < p.n) : p.omega i = p.omega 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨A,ht⟩ := p.test i hi
      have eq := polarization (p.mass i * (p.omega (i+1) - p.omega i)) A
        (fun t => by simpa only [zero,zero_add] using ht t)
      have q := (mul_eq_zero.mp eq).resolve_left (p.pos i hi).ne'
      exact (sub_eq_zero.mp q).trans (ih (Nat.lt_of_succ_lt hi))
  rw [p.generate]
  apply on_generators
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  rw [p.eq i hi j hj,rot i hi,rot j hj,sub_self,zero_mul]

variable {F : Type}

/-- The incidence hypothesis for a face of dimension ≥3 uses the
basis dual to independent supporting normals of some of its facets. -/
structure Family (F W : Type) [AddCommGroup W] [Module ℝ W] where
  top : F
  dim : F → ℕ
  plane : F → Submodule ℝ W
  reduce : ∀ f, 2 < dim f → ∃ s : Set W, plane f = Submodule.span ℝ s ∧
    ∀ x ∈ s, ∀ y ∈ s, ∃ g, dim g < dim f ∧ x ∈ plane g ∧ y ∈ plane g

/-- B is the derivative of the scalar product. A segment is handled
by its own edge constraint and a point has zero direction space. -/
def Local (B : Form W) (A : Family F W) : Prop :=
  ∀ f, A.dim f ≤ 2 →
    (A.dim f < 2 ∧ vanishes B (A.plane f)) ∨ (∃ p : Polygon B (A.plane f), p.gap = 0)

theorem propagate {B : Form W} {A : Family F W} (h : Local B A) (f : F) :
    vanishes B (A.plane f) := by
  by_cases low : A.dim f ≤ 2
  · rcases h f low with a | p
    · exact a.2
    · obtain ⟨q,hq⟩ := p
      exact polygon _ _ q hq
  obtain ⟨s,sp,step⟩ := A.reduce f (lt_of_not_ge low)
  rw [sp]
  apply on_generators
  intro x hx y hy
  obtain ⟨g,lt,hg,kg⟩ := step x hx y hy
  exact propagate h g x hg y kg
termination_by A.dim f

theorem all_chords {V : Type} {B : Form W} {A : Family F W} (h : Local B A)
    (r : V → W) (included : ∀ i j, r i - r j ∈ A.plane A.top)
    (d₀ d₁ : V → V → ℝ) (rate : ∀ i j, B (r i-r j) (r i-r j) = d₁ i j - d₀ i j) :
    d₀ = d₁ := by
  funext i j
  have a := propagate h A.top _ (included i j) _ (included i j)
  rw [rate] at a
  exact (sub_eq_zero.mp a).symm

#print axioms on_generators
#print axioms polarization
#print axioms polygon
#print axioms propagate
#print axioms all_chords
end WinterFaces
