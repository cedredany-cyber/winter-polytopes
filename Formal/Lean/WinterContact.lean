module
/- Lean module port of Daniel Kanaan, Winter supplement 1.0.0.
   Imports and visibility changed for Lean 4.36.0. -/
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The finite-dimensional step from two supporting inequalities to an
equilibrium stress.  All edges have an arbitrary fixed orientation.
A coefficient may vanish, so the two supports need not coincide.
-/

namespace WinterContact

/-- A nonnegative quadratic on the whole line with a root at zero
has no linear term.  The proof uses a single additional test point. -/
theorem zero_linear (a b : ℝ)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t) : b = 0 := by
  have ha : 0 ≤ a := by linarith [h 1, h (-1)]
  have hp : 0 < a + 1 := by linarith
  have hx := h (-b / (a + 1))
  field_simp at hx
  by_contra hb
  have hb2 := sq_pos_of_ne_zero hb
  nlinarith [mul_nonneg ha hb2.le]

variable {V D E : Type*} [Fintype V] [Fintype D] [Fintype E]

/-- Positions indexed by a finite vertex set and coordinate set. -/
abbrev Pos (V D : Type*) := V → D → ℝ

def move (X Y : Pos V D) (t : ℝ) : Pos V D :=
  fun i k => X i k + t * Y i k

def pairing (B X : Pos V D) : ℝ := ∑ i, ∑ k, B i k * X i k

variable (l r : E → V)

def lengthSq (X : Pos V D) (e : E) : ℝ :=
  ∑ k, (X (l e) k - X (r e) k) ^ 2

def energy (w : E → ℝ) (X : Pos V D) : ℝ :=
  ∑ e, w e * lengthSq l r X e

def work (w : E → ℝ) (X Y : Pos V D) : ℝ :=
  ∑ e, w e * ∑ k, (X (l e) k - X (r e) k) * (Y (l e) k - Y (r e) k)

theorem expand_pairing (B X Y : Pos V D) (t : ℝ) :
    pairing B (move X Y t) = pairing B X + t * pairing B Y := by
  unfold pairing move
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [Fintype V] in
theorem expand_energy (w : E → ℝ) (X Y : Pos V D) (t : ℝ) :
    energy l r w (move X Y t) =
       energy l r w X + 2 * work l r w X Y * t + energy l r w Y * t ^ 2 := by
  unfold energy work lengthSq move
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The gap between a quadratic support and the linear lower bound
has zero first variation at contact. -/
theorem one_support (w : E → ℝ) (Q B : Pos V D)
    (h : ∀ X : Pos V D, pairing B X ≤ pairing B Q +
                          (energy l r w X - energy l r w Q) / 2)
    (Y : Pos V D) : work l r w Q Y = pairing B Y := by
  apply sub_eq_zero.mp
  apply zero_linear (energy l r w Y)
  intro t
  have ht := h (move Q Y t)
  rw [expand_pairing, expand_energy] at ht
  linarith

/-- Two supports from the same labelled edges.  The edge hypothesis
already implies equality of the two optimized values. -/
theorem two_supports (P Q B : Pos V D) (u v : E → ℝ) (F : Pos V D → ℝ)
    (len : ∀ e, lengthSq l r P e = lengthSq l r Q e)
    (upperP : ∀ X, F X ≤ F P + (energy l r u X - energy l r u P) / 2)
    (upperQ : ∀ X, F X ≤ F Q + (energy l r v X - energy l r v Q) / 2)
    (lower : ∀ X, pairing B X ≤ F X)
    (touch : pairing B Q = F Q) :
    F P = F Q ∧
      ∀ Y, work l r u Q Y = pairing B Y ∧ work l r v Q Y = pairing B Y := by
  have eqE (w : E → ℝ) : energy l r w P = energy l r w Q := by
    unfold energy
    simp_rw [len]
  have equal : F P = F Q := by
    have hu := upperP Q
    have hv := upperQ P
    rw [eqE u] at hu
    rw [eqE v] at hv
    linarith
  refine ⟨equal, fun Y => ⟨?_, ?_⟩⟩
  · apply one_support l r u Q B _ Y
    intro X
    rw [touch, ← equal, ← eqE u]
    exact (lower X).trans (upperP X)
  · apply one_support l r v Q B _ Y
    intro X
    rw [touch]
    exact (lower X).trans (upperQ X)

variable [DecidableEq V] [DecidableEq D]

def delta (i j : V) : ℝ := if j = i then 1 else 0

def test (i : V) (k : D) : Pos V D :=
  fun j h => if h = k then delta i j else 0

/-- Row i, column k of the weighted graph Laplacian applied to X. -/
def lap (w : E → ℝ) (X : Pos V D) : Pos V D :=
  fun i k => ∑ e, w e * ((X (l e) k - X (r e) k) *
    (delta i (l e) - delta i (r e)))

theorem pairing_test (B : Pos V D) (i : V) (k : D) :
    pairing B (test i k) = B i k := by
  simp [pairing, test, delta, mul_ite]

omit [Fintype V] in
theorem work_test (w : E → ℝ) (X : Pos V D) (i : V) (k : D) :
    work l r w X (test i k) = lap l r w X i k := by
  have step (e : E) (h : D) :
      test i k (l e) h - test i k (r e) h =
      if h = k then delta i (l e) - delta i (r e) else 0 := by
    by_cases h' : h = k <;> simp [test, h']
  simp [work, lap, step, mul_ite]

/-- End of T.9 and beginning of G.1.  No differentiability or
concavity of F is needed beyond the stated support inequalities. -/
theorem equilibrium (P Q B : Pos V D) (u v : E → ℝ) (F : Pos V D → ℝ)
    (len : ∀ e, lengthSq l r P e = lengthSq l r Q e)
    (upperP : ∀ X, F X ≤ F P + (energy l r u X - energy l r u P) / 2)
    (upperQ : ∀ X, F X ≤ F Q + (energy l r v X - energy l r v Q) / 2)
    (lower : ∀ X, pairing B X ≤ F X)
    (touch : pairing B Q = F Q) :
    F P = F Q ∧ lap l r u Q = B ∧ lap l r v Q = B ∧
      lap l r (fun e => u e - v e) Q = 0 := by
  obtain ⟨eq, out⟩ := two_supports l r P Q B u v F len upperP upperQ lower touch
  have row (i : V) (k : D) := out (test i k)
  simp_rw [work_test, pairing_test] at row
  refine ⟨eq, funext fun i => funext fun k => (row i k).1,
          funext fun i => funext fun k => (row i k).2, ?_⟩
  funext i k
  change lap l r (fun e => u e - v e) Q i k = 0
  have same := (row i k).1.trans (row i k).2.symm
  unfold lap at same ⊢
  simp only [sub_mul, Finset.sum_sub_distrib] at same ⊢
  exact sub_eq_zero.mpr same

#print axioms equilibrium
end WinterContact

namespace WinterContact

variable {V D E : Type*} [Fintype D] [Fintype E] [DecidableEq V]
variable (l r : E → V)

/-- Signed contribution of one incident ray to a test linear functional.
The convention here uses the outgoing vector, opposite to the Laplacian. -/
def ray (w : E → ℝ) (Q : Pos V D) (i : V) (a : D → ℝ) (e : E) : ℝ :=
  ∑ k, a k * (w e * ((Q (r e) k - Q (l e) k) *
         (delta i (l e) - delta i (r e))))

/-- Local algebraic obstruction at a vertex. The geometric argument
constructing the separating functional from two consecutive sign blocks
is separate. -/
theorem no_separation (w : E → ℝ) (Q : Pos V D) (i : V) (a : D → ℝ)
    (stress : lap l r w Q = 0)
    (weak : ∀ e, 0 ≤ ray l r w Q i a e)
    (strict : ∃ e, 0 < ray l r w Q i a e) : False := by
  have total : (∑ e, ray l r w Q i a e) = 0 := by
    unfold ray
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    have hk : lap l r w Q i k = 0 := by rw [stress]; rfl
    unfold lap at hk
    rw [← Finset.mul_sum]
    have swap (e : E) : Q (r e) k - Q (l e) k = -(Q (l e) k - Q (r e) k) :=
      (neg_sub _ _).symm
    simp only [swap, neg_mul, mul_neg, Finset.sum_neg_distrib, hk, neg_zero, mul_zero]
  obtain ⟨e, he⟩ := strict
  have h := Finset.single_le_sum (f := ray l r w Q i a)
       (fun j (_ : j ∈ Finset.univ) => weak j) (Finset.mem_univ e)
  exact (not_lt_of_ge (h.trans_eq total)) he

#print axioms no_separation
end WinterContact
