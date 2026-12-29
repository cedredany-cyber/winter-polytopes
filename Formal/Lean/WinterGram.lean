module
/- Lean module port of Daniel Kanaan, Winter supplement 1.0.0.
   Imports and visibility changed for Lean 4.36.0. -/
public import Formal.Lean.WinterSupport

@[expose] public section
open Set Filter Topology
noncomputable section
namespace WinterGram
set_option maxHeartbeats 600000
/-- f(t,u) is F evaluated on the interpolated Gram matrix plus u vvᵀ.
The directional derivative along the unperturbed segment is zero. -/
def Jet (f : ℝ → ℝ → ℝ) (s d : ℝ) : Prop :=
  ∀ r ∈ Icc (0:ℝ) 1, ∀ h : ℝ, 0 < h →
    Tendsto (fun u => (f ((1-u)*s+u*r) (u*h) - f s 0)/u)
      (𝓝[>] 0) (𝓝 (h*d))
def Mix (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) 1, ∀ h : ℝ, 0 < h →
    ∀ u ∈ Ioo (0:ℝ) 1, (1-u)*f s 0 + u*f r h ≤ f ((1-u)*s+u*r) (u*h)

theorem one_side {f : ℝ → ℝ → ℝ} (m : Mix f) {s r a b : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) (eq : f s 0 = f r 0)
    (js : Jet f s a) (jr : Jet f r b) : b ≤ a := by
  have H (h : ℝ) (hh : 0 < h) : f r h - f s 0 ≤ h*a := by
    apply ge_of_tendsto (js r hr h hh)
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with u hu
    exact (le_div_iff₀ hu.1).mpr (by linarith [m s hs r hr h hh u hu])
  have d := jr r hr 1 zero_lt_one
  rw [one_mul] at d
  apply le_of_tendsto d
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  rw [show (1-h)*r+h*r=r by ring, mul_one, ←eq]
  exact (div_le_iff₀ hh).mpr (by linarith [H h hh])

theorem common {f : ℝ → ℝ → ℝ} (m : Mix f) {s r a b : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) (eq : f s 0 = f r 0)
    (js : Jet f s a) (jr : Jet f r b) : a = b :=
  le_antisymm (one_side m hr hs eq.symm jr js) (one_side m hs hr eq js jr)

variable {V : Type} [Fintype V] [DecidableEq V]
def form (L : V → V → ℝ) (v : V → ℝ) := (∑ i, ∑ j, v i * L i j * v j)/2
def basis (i : V) (x : V) : ℝ := if x = i then 1 else 0
theorem polar (L : V → V → ℝ) (sym : ∀ i j, L i j = L j i) (i j : V) :
    form L (basis i + basis j) - form L (basis i) - form L (basis j) = L i j := by
  unfold form
  simp only [Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  simp [basis,ite_mul,mul_ite]
  rw [sym j i]
  ring

theorem interface (f : (V → ℝ) → ℝ → ℝ → ℝ) (m : ∀ v, Mix (f v))
    {s r : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (eq : ∀ v, f v s 0 = f v r 0) {L M : V → V → ℝ}
    (hl : ∀ i j, L i j = L j i) (hm : ∀ i j, M i j = M j i)
    (js : ∀ v, Jet (f v) s (form L v)) (jr : ∀ v, Jet (f v) r (form M v)) :
    L = M := by
  have C : form L = form M := funext fun v => common (m v) hs hr (eq v) (js v) (jr v)
  funext i j
  rw [←polar L hl i j,←polar M hm i j,C]

#print axioms one_side
#print axioms common
#print axioms polar
#print axioms interface
end WinterGram
