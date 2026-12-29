module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Group12
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Formal.Lean.WinterGaussian
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/- Source file Formal/Lean/WinterPhysical.lean -/
section
open Set MeasureTheory Filter Topology WinterCells WinterBump WinterInterface
open scoped RealInnerProductSpace
noncomputable section
namespace WinterRadial
set_option maxHeartbeats 850000
variable {W V : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]

abbrev Plane (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :=
    EuclideanSpace ℝ (Fin (Module.finrank ℝ W - 1))

/-- The area representation is required only on the relative interior of each
sheet. It is not a condition on gradients or on the behavior at junctions. -/
structure Area (r : V → W) (b : V → ℝ) (ρ : W → ℝ) (μ : V → V → Measure W) : Prop where
  cont : Continuous ρ
  pos : ∀ x, 0 < ρ x
  support : ∀ i j, i ≠ j → ∀ᵐ x ∂μ i j, strictPair r b i j x
  chart : ∀ i j, i ≠ j → ∀ c, ⟪r i,c⟫ + b i = ⟪r j,c⟫ + b j →
    ∀ A : Plane W →ₗᵢ[ℝ] W, (∀ x, (∃ y, A y = x) ↔ ⟪r j-r i,x⟫ = 0) →
    ∀ f : W → ℝ, Continuous f →
      (∫ x, f x ∂μ i j) =
        (∫ u in {u | strictPair r b i j (c + A u)}, f (c+A u) * ρ (c+A u)) / ‖r j-r i‖

variable {r : V → W} {b : V → ℝ} {μ : V → V → Measure W} {ρ : W → ℝ}
  {i j k : V} {c N : W} {δ : ℝ} [Fintype V]

omit [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] in
theorem term_cont {φ h : W → ℝ} (hd : ContDiff ℝ 1 φ) (hc : Continuous h) (u v : W) :
    Continuous (term φ h u v) :=
  ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub (hc.mul hd.continuous)

omit [BorelSpace W] [FiniteDimensional ℝ W] in
theorem read_one (surf : Area r b ρ μ) (ij : i ≠ j)
    (tie : ⟪r i,c⟫ + b i = ⟪r j,c⟫ + b j)
    (loc : ∀ z : W, ‖z‖ < δ → (strictPair r b i j (c+z) ↔
      ⟪r j-r i,z⟫ = 0 ∧ ⟪N,z⟫ < 0))
    {A : Plane W →ₗᵢ[ℝ] W} {n : Plane W} (hn : ‖n‖ = 1) (an : A n = -N)
    (ran : ∀ x, (∃ y, A y = x) ↔ ⟪r j-r i,x⟫ = 0)
    {ε : ℝ} (he : 0 < ε) (le : ε < δ) {h : W → ℝ} (ch : Continuous h) (v : W) :
    (∫ x, term (bump c ε) h (r j-r i) v x ∂μ i j) =
      onSheet A n ρ h v c ε / ‖r j-r i‖ := by
  rw [surf.chart i j ij c tie A ran _ (term_cont (smooth c he) ch _ _)]
  rw [integral_zoom A hn an (fun u => (ran _).mp ⟨u,rfl⟩) loc he le]

omit [BorelSpace W] [FiniteDimensional ℝ W] in
/-- At the center of the face only two summands survive for vertex i. -/
theorem read_star [DecidableEq V] (surf : Area r b ρ μ) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (s : HalfSheets r b i j k c δ)
    {ε : ℝ} (he : 0 < ε) (le : ε < δ) (h : V → W → ℝ) (v : V → W) :
    (∑ l ∈ Finset.univ.erase i, ∫ x, term (bump c ε) (h l) (r l-r i) (v l) x ∂μ i l) =
      (∫ x, term (bump c ε) (h j) (r j-r i) (v j) x ∂μ i j) +
      (∫ x, term (bump c ε) (h k) (r k-r i) (v k) x ∂μ i k) := by
  let f (l : V) := ∫ x, term (bump c ε) (h l) (r l-r i) (v l) x ∂μ i l
  have sm : ({j,k} : Finset V) ⊆ Finset.univ.erase i := by
    intro l ml
    simp only [Finset.mem_insert,Finset.mem_singleton] at ml
    apply Finset.mem_erase.mpr
    exact ⟨ml.elim (fun h => h.symm ▸ ij.symm) (fun h => h.symm ▸ ik.symm), Finset.mem_univ _⟩
  have z : ∀ l ∈ Finset.univ.erase i, l ∉ ({j,k} : Finset V) → f l = 0 := by
    intro l ml ne
    have li := (Finset.mem_erase.mp ml).1
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ne
    apply integral_eq_zero_of_ae
    filter_upwards [surf.support i l li.symm] with x hx
    apply outside _ _ _ _ _ he
    exact le_of_not_gt fun a => s.otherAt li ne.1 ne.2 (a.trans le) hx
  change (∑ l ∈ Finset.univ.erase i, f l) = f j + f k
  rw [← Finset.sum_subset sm z,Finset.sum_pair jk]

#print axioms term_cont
#print axioms read_one
#print axioms read_star
end WinterRadial
end
end

/- Source file Formal/Lean/WinterBalance.lean -/
section
open Set MeasureTheory Filter Topology WinterCells WinterBump WinterInterface
open scoped RealInnerProductSpace
noncomputable section
namespace WinterRadial
set_option maxHeartbeats 1100000
variable {W V : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace W] [FiniteDimensional ℝ W]
  [Fintype V] [DecidableEq V]
  {r w : V → W} {b db : V → ℝ} {μ : V → V → Measure W} {ρ : W → ℝ}

def diff (w : V → W) (db : V → ℝ) (i j : V) (x : W) :=
  ⟪w j-w i,x⟫ + db j - db i

def Equation (r w : V → W) (db : V → ℝ) (μ : V → V → Measure W) : Prop :=
  ∀ i c ε, 0 < ε →
    (∑ l ∈ Finset.univ.erase i, ∫ x, term (bump c ε) (diff w db i l)
      (r l-r i) (w l-w i) x ∂μ i l) = 0

/-- Two incident sheets, expressed in actual orthonormal coordinates.
No integration by parts on a wedge and no assumptions on the shifts db. -/
theorem corner_balance (surf : Area r b ρ μ) (e : Equation r w db μ)
    {c : W} {δ : ℝ} {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (s : HalfSheets r b i j k c δ) (dp : 0 < δ) :
    sheetFlux (r j-r i) (r k-r i) (w j-w i) +
      sheetFlux (r k-r i) (r j-r i) (w k-w i) = 0 := by
  obtain ⟨A,n,hn,an,ra⟩ := chartIso _ _ s.nonzeroLeft s.unitLeft s.orthLeft
  obtain ⟨B,m,hm,bm,rb⟩ := chartIso _ _ s.nonzeroRight s.unitRight s.orthRight
  have hc (l : V) : Continuous (diff w db i l) :=
    ((continuous_const.inner continuous_id).add continuous_const).sub continuous_const
  have eq := cancel (A:=A) (B:=B) hn hm (w j-w i) (w k-w i) c surf.cont (surf.pos c)
    (hc j) (hc k) ‖r j-r i‖ ‖r k-r i‖
  have out : ⟪w j-w i,A n⟫ / ‖r j-r i‖ + ⟪w k-w i,B m⟫ / ‖r k-r i‖ = 0 := by
    apply eq
    filter_upwards [Ioo_mem_nhdsGT dp] with ε hε
    have h := e i c ε hε.1
    have star := read_star surf ij ik jk s hε.1 hε.2 (diff w db i) (fun l => w l - w i)
    rw [star,read_one surf ij s.centerLeft s.left hn an ra hε.1 hε.2 (hc j),
      read_one surf ik s.centerRight s.right hm bm rb hε.1 hε.2 (hc k)] at h
    exact h
  rw [an,bm,inner_neg_right,inner_neg_right,neg_div,neg_div,←neg_add,neg_eq_zero] at out
  rw [sheetFlux_eq_unit,sheetFlux_eq_unit]
  exact out

variable [Nonempty V]

/-- At positive gap the quadratic bound is automatic. At equality the weak
equation supplies the whole conormal cancellation, including nonsimple faces. -/
theorem flux_test (live : Live Finset.univ r b) (surf : Area r b ρ μ)
    {gap : ℝ} (pos : 0 ≤ gap)
    (eq : gap = 0 → Equation r w db μ) :
    FluxTest r w b gap := by
  intro q two i j k ij ik jk left right
  rcases pos.eq_or_lt with z|p
  · obtain ⟨c,δ,dp,s⟩ := halfSheets live q two i j k ij ik jk left right
    have d := corner_balance surf (eq z.symm) ij ik jk s dp
    refine ⟨1,0,one_pos,fun t => ?_⟩
    rw [d];simp [pos]
  · let S := sheetFlux (r j-r i) (r k-r i) (w j-w i) +
      sheetFlux (r k-r i) (r j-r i) (w k-w i)
    refine ⟨1,S^2/gap,one_pos,fun t => ?_⟩
    change 0 ≤ gap + 2*t*(1*S) + t^2*(S^2/gap)
    have h : gap + 2*t*(1*S) + t^2*(S^2/gap) = (gap + t*S)^2/gap := by
      field_simp
      ring
    rw [h]
    exact div_nonneg (sq_nonneg _) p.le

#print axioms corner_balance
#print axioms flux_test
end WinterRadial
end
end

/- Source file Formal/Lean/WinterCenter.lean -/
section

/-! Orthogonal projection onto the weighted difference space, with
zero-weight edges allowed. A single volume inequality for the original
tests suffices for all their constant shifts. -/
noncomputable section
open MeasureTheory Filter Topology WinterFluxLimit WinterTangential WinterInterface
open scoped RealInnerProductSpace
namespace WinterCenter
variable {E C : Type} [Fintype E] [AddCommGroup C] [Module ℝ C]
  (d : C →ₗ[ℝ] (E → ℝ))

def weighted (M : E → ℝ) : C →ₗ[ℝ] EuclideanSpace ℝ E where
  toFun c := WithLp.toLp 2 (fun a => Real.sqrt (M a) * d c a)
  map_add' c g := by ext a; simp [mul_add]
  map_smul' t c := by ext a; simp; ring

theorem solve (M B : E → ℝ) (mass : ∀ a, 0 < M a ∨ (M a = 0 ∧ B a = 0)) :
    ∃ c, ∀ u, ∑ a, (B a + M a * d c a) * d u a = 0 := by
  let y : EuclideanSpace ℝ E := WithLp.toLp 2 (fun a => - B a / Real.sqrt (M a))
  let K := (weighted d M).range
  obtain ⟨c,hc⟩ := LinearMap.mem_range.mp (K.starProjection_apply_mem y)
  refine ⟨c,fun u => ?_⟩
  have he := (K.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal y)
    (weighted d M u) (LinearMap.mem_range_self _ u)
  rw [← hc,PiLp.inner_apply] at he
  rw [← neg_eq_zero]
  rw [← Finset.sum_neg_distrib,← he]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [PiLp.sub_apply,weighted,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,
    y,Real.inner_apply]
  rcases mass a with ha | ⟨ha,hb⟩
  · have hs := Real.sqrt_pos.mpr ha
    have hz := Real.sq_sqrt ha.le
    field_simp
    linear_combination d c a * d u a * hz
  · simp [ha,hb]

variable {X : Type} [MeasurableSpace X] {μ : E → Measure X} {h : E → X → ℝ}

theorem centered_min (fin : ∀ a, IsFiniteMeasure (μ a))
    (i : ∀ a, Integrable (h a) (μ a)) (j : ∀ a, Integrable (fun x => h a x ^ 2) (μ a)) :
    ∃ c, (∀ u, ∑ a, (∫ x, h a x + d c a ∂μ a) * d u a = 0) ∧
      ∀ w, (∑ a, ∫ x, (h a x + d c a)^2 ∂μ a) ≤
        ∑ a, ∫ x, (h a x + d w a)^2 ∂μ a := by
  let M := fun a => (μ a).real Set.univ
  let B := fun a => ∫ x, h a x ∂μ a
  have mass (a : E) : 0 < M a ∨ (M a = 0 ∧ B a = 0) := by
    let _ := fin a
    by_cases hz : μ a = 0
    · simp [M,B,hz]
    · let _ : NeZero (μ a) := ⟨hz⟩
      exact Or.inl measureReal_univ_pos
  obtain ⟨c,hc⟩ := solve d M B mass
  refine ⟨c,?_,?_⟩
  · intro u
    have e (a : E) : (∫ x, h a x + d c a ∂μ a) = B a + M a * d c a := by
      let _ := fin a
      rw [integral_add (i a) (integrable_const _),integral_const]
      rfl
    simp_rw [e]
    exact hc u
  · intro w
    have ident (a : E) (t : ℝ) :
        (∫ x, (h a x+t)^2 ∂μ a) = cost (M a) (B a) (∫ x, h a x^2 ∂μ a) t := by
      let _ := fin a
      simpa [M,B,integral_const] using (expand_cost _ (i a) (j a) t).symm
    rw [← add_zero (∑ a, ∫ x, (h a x + d c a)^2 ∂μ a),← mul_zero (2:ℝ),
      ← hc (w-c),Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [ident,ident,map_sub,Pi.sub_apply]
    have hm : 0 ≤ M a := measureReal_nonneg
    unfold cost
    nlinarith [mul_nonneg hm (sq_nonneg (d w a-d c a))]
#print axioms solve
#print axioms centered_min

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [BorelSpace X]
  {V Y : Type} [MeasurableSpace Y] {ν : Measure X} {A : Chart V Y ν} {f g : X → ℝ}
omit [InnerProductSpace ℝ X] [BorelSpace X] in
theorem add (hf : Admissible A f) (hg : Admissible A g) :
    Admissible A (fun x => f x + g x) := by
  obtain ⟨i,F,hF,dF⟩ := hf
  obtain ⟨j,G,hG,dG⟩ := hg
  refine ⟨(fun n => (i n).add (j n)),F+G,hF.add hG,?_⟩
  filter_upwards [dF,dG] with y hy hz t
  rw [mul_add]
  exact (norm_add_le _ _).trans (add_le_add (hy t) (hz t))

omit [InnerProductSpace ℝ X] [BorelSpace X] in
theorem mul (hf : Admissible A f) (k : ℝ) :
    Admissible A (fun x => f x * k) := by
  obtain ⟨i,F,hF,dF⟩ := hf
  refine ⟨(fun n => (i n).mul_const k),_,hF.mul_const ‖k‖,?_⟩
  filter_upwards [dF] with y hy t
  rw [← mul_assoc,norm_mul]
  exact mul_le_mul_of_nonneg_right (hy t) (norm_nonneg _)

omit [InnerProductSpace ℝ X] [BorelSpace X] in
theorem constant (hf : Admissible A (fun _ => 1)) (k : ℝ) :
    Admissible A (fun _ => k) := by
  simpa only [one_mul] using mul hf k

omit [InnerProductSpace ℝ X] [BorelSpace X] in
theorem shift_square (ho : Admissible A (fun _ => 1)) (hf : Admissible A f)
    (hs : Admissible A (fun x => f x^2)) (k : ℝ) :
    Admissible A (fun x => (f x + k)^2) := by
  have eq : (fun x => (f x + k)^2) = fun x => f x^2 + f x * (2*k) + k^2 := by
    funext x; ring
  rw [eq]
  exact add (add hs (mul hf _)) (constant ho _)

variable [DecidableEq E] {r : E → X}

omit [BorelSpace X] [MeasurableSpace X] in
theorem shift_test (S : E → X → ℝ) (r z : E → X) (h : E → X → ℝ) (k : E → ℝ)
    (m : ℕ) (a : E) :
    test S r z (fun a x => h a x + k a) m a = fun x => test S r z h m a x + k a := by
  funext x
  simp only [test,WinterTangential.extend,add_sub_add_right_eq_sub]
  ring

omit [BorelSpace X] [MeasurableSpace X] in
theorem shift_energy (h : X → ℝ) (k : ℝ) :
    energy (fun x => h x + k) = energy h := by
  funext x
  simp only [energy,fderiv_add_const]

def shifted (I : Input V Y d μ r h) (c : C) :
    Input V Y d μ r (fun a x => h a x + d c a) where
  A := I.A
  S := I.S
  z := I.z
  smooth := I.smooth
  good := I.good
  mass := I.mass
  linear m a := by
    rw [shift_test]
    exact add (I.linear m a) (constant (I.mass a) _)
  square m a := by
    rw [shift_test]
    exact shift_square (I.mass a) (I.linear m a) (I.square m a) _
  grad m a := by
    rw [shift_test,shift_energy]
    exact I.grad m a
  volume m n := by
    obtain ⟨u,hu⟩ := I.volume m n
    refine ⟨u-c,?_⟩
    simp only [shift_test,shift_energy,map_sub,Pi.sub_apply,add_add_sub_cancel]
    exact hu

#print axioms shifted

/-- The non-centred version, including existence and global minimality
of one choice of constants. No affine restriction on the tests. -/
theorem minimum (I : Input V Y d μ r h)
    (hh : ∀ a, ContDiff ℝ 1 (h a))
    (i : ∀ a, Integrable (h a) (μ a))
    (j : ∀ a, Integrable (fun x => h a x ^ 2) (μ a))
    (hi : ∀ a, Integrable (energy (h a)) (μ a)) :
    ∃ c, (∀ w, (∑ a, ∫ x, (h a x + d c a)^2 ∂μ a) ≤
        ∑ a, ∫ x, (h a x + d w a)^2 ∂μ a) ∧
      (∑ a, ∫ x, (h a x + d c a)^2 ∂μ a) ≤
        ∑ a, ∫ x, ‖(fderiv ℝ (h a) x).comp (tang (r a))‖^2 ∂μ a := by
  obtain ⟨c,hc,mn⟩ := centered_min d (fun a => (I.A a).fin) i j
  refine ⟨c,mn,?_⟩
  have hh' (a : E) : ContDiff ℝ 1 (fun x => h a x + d c a) :=
    (hh a).add contDiff_const
  have hi' (a : E) : Integrable (energy (fun x => h a x + d c a)) (μ a) := by
    rw [shift_energy]
    exact hi a
  simpa only [fderiv_add_const] using tangential (shifted d I c) hh' hi' hc

/-- Canonical oriented edge map, supplied by its endpoints. -/
def differences {L : Type} (head tail : E → L) : (L → ℝ) →ₗ[ℝ] E → ℝ where
  toFun c a := c (head a) - c (tail a)
  map_add' c g := by ext a; simp; ring
  map_smul' t c := by ext a; simp; ring
#print axioms minimum
#print axioms differences
end WinterCenter

namespace WinterCenter
open WinterLayer ProbabilityTheory
variable {X V Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [BorelSpace X]
    {ν : Measure X} (A : Chart V Y ν)

omit [InnerProductSpace ℝ X] [BorelSpace X] in
theorem mass_admissible : Admissible A (fun _ => 1) := by
  let _ := A.L.finite
  refine ⟨fun n => ?_,fun _ => φ 0,integrable_const _,?_⟩
  · let _ := A.finite n
    exact integrable_const _
  · filter_upwards with y t
    rw [mul_one,Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    simp only [φ,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    nlinarith [sq_nonneg t]

omit [InnerProductSpace ℝ X] in
theorem linear_admissible {f : X → ℝ} (hc : Continuous f)
    (hs : Admissible A (fun x => f x ^ 2)) : Admissible A f := by
  have hn (r : ℝ) : ‖r‖ ≤ 1 + r^2 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (r+1)],by nlinarith [sq_nonneg (r-1)]⟩
  obtain ⟨i,H,hH,dom⟩ := add (mass_admissible A) hs
  refine ⟨fun n => (i n).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => hn _),H,hH,?_⟩
  filter_upwards [dom] with y hy t
  refine le_trans ?_ (hy t)
  rw [norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (hn _).trans (le_abs_self _)
#print axioms mass_admissible
#print axioms linear_admissible
end WinterCenter
end
end

/- Source file Formal/Lean/WinterTriangle.lean -/
section
/-!
Scalar proof. The cycle identity computes the exact loss of projection
to differences. Pair weights use the full ordered product and a factor 1/2.
No hypotheses on a differential equation are made here.
-/
open WinterGaussian Matrix MeasureTheory
noncomputable section
namespace WinterTriangle
set_option maxHeartbeats 800000
variable {ι : Type*} [Fintype ι]
local notation "Tab" => ι → ι → ℝ
def mean (p : ι → ℝ) (r : Tab) (i : ι) := ∑ j, p j * r i j
def proj (p : ι → ℝ) (r : Tab) (i j : ι) := mean p r i - mean p r j
def curl (r : Tab) (i j k : ι) := r i j + r j k + r k i
def normSq (p : ι → ℝ) (r : Tab) := (∑ i, ∑ j, p i * p j * (r i j)^2)/2
def skew (S : Tab) (i j : ι) := S j i - S i j
def cent (p : ι → ℝ) (Y : Tab) (i j : ι) :=
  Y i j - mean p Y i - (∑ k, p k * Y k j) + ∑ k, p k * mean p Y k
def step (v : ι → ℝ) (Y : Tab) (i j : ι) :=
  v i - v j - (Y i i - Y j i + (Y i j - Y j j))
def scaled (p : ι → ℝ) (S : Tab) : Matrix ι ι ℝ :=
  fun i j => Real.sqrt (p i * p j) * S i j

variable {p : ι → ℝ} {r z : ι → ι → ℝ}

theorem centered (hp : ∑ i, p i = 1) (Y : Tab) (i : ι) :
    mean p (skew (cent p Y)) i = 0 := by
  have C : (∑ j, p j * (∑ k, p k * Y k j)) = ∑ k, p k * mean p Y k := by
    simp only [mean, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have R : (∑ j, p j * Y i j) = mean p Y i := rfl
  change (∑ j, p j * skew (cent p Y) i j) = 0
  simp only [skew,cent,mul_add,mul_sub,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,←Finset.sum_mul,hp,one_mul,R]
  linarith

theorem circulation (p v : ι → ℝ) (Y : Tab) (i j k : ι) :
    curl (step v Y) i j k = curl (skew (cent p Y)) i j k := by
  unfold curl step skew cent
  ring

theorem cycle_decomposition (hp : ∑ i, p i = 1)
    (hr : ∀ i j, r i j = -r j i) (hz : ∀ i j, z i j = -z j i)
    (he : ∀ i, mean p z i = 0) (hc : ∀ i j k, curl r i j k = curl z i j k) (i j : ι) :
    r i j = proj p r i j + z i j := by
  have aux (k : ι) : r i j + r j k - r i k = z i j + z j k - z i k := by
    simpa only [curl,hr k i,hz k i,sub_eq_add_neg] using hc i j k
  have E := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun k _ => congrArg (fun x : ℝ => p k * x) (aux k))
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.sum_mul,hp,one_mul] at E
  have hi := he i
  have hj := he j
  unfold proj mean
  unfold mean at hi hj
  linarith

theorem orthogonal (p : ι → ℝ) (u : ι → ℝ)
    (hz : ∀ i j, z i j = -z j i) (he : ∀ i, mean p z i = 0) :
    (∑ i, ∑ j, p i * p j * (u i-u j) * z i j) = 0 := by
  have L : (∑ i, ∑ j, p i * u i * (p j * z i j)) = 0 := by
    simp only [←Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro i _
    exact mul_eq_zero_of_right _ (he i)
  have R : (∑ i, ∑ j, p j * u j * (p i * z j i)) = 0 := by
    rw [Finset.sum_comm]
    exact L
  rw [←show (∑ i, ∑ j, p i * u i * (p j * z i j)) +
    (∑ i, ∑ j, p j * u j * (p i * z j i)) = 0 by rw [L,R,add_zero]]
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hz i j]
  ring


theorem projection_loss (hp : ∑ i, p i = 1)
    (hr : ∀ i j, r i j = -r j i) (hz : ∀ i j, z i j = -z j i)
    (he : ∀ i, mean p z i = 0) (hc : ∀ i j k, curl r i j k = curl z i j k) :
    normSq p r = normSq p (proj p r) + normSq p z := by
  let d := proj p r
  have K : (∑ i, ∑ j, p i * p j * d i j * z i j) = 0 := orthogonal p (mean p r) hz he
  have id (i j : ι) : p i*p j*(r i j)^2 =
       p i*p j*(d i j)^2 + p i*p j*(z i j)^2 + 2*(p i*p j*d i j*z i j) := by
    rw [cycle_decomposition hp hr hz he hc i j]
    change p i*p j*(d i j+z i j)^2 = _
    ring
  change normSq p r = normSq p d + normSq p z
  simp only [normSq,id,Finset.sum_add_distrib,←Finset.mul_sum,K]
  ring

theorem scalar_loss (hp : ∑ i, p i = 1) (v : ι → ℝ) (Y : Tab) :
    normSq p (step v Y) =
      normSq p (proj p (step v Y)) + normSq p (skew (cent p Y)) := by
  apply projection_loss hp _ _ (centered hp Y) (circulation p v Y)
  · intro i j
    unfold step
    ring
  · intro i j
    exact (neg_sub _ _).symm

theorem loss_trace (hn : ∀ i, 0 ≤ p i) (S : Tab) :
    normSq p (skew S) =
      trace ((scaled p S)ᵀ * scaled p S) - trace (scaled p S * scaled p S) := by
  let t (i j : ι) := scaled p S j i * scaled p S j i - scaled p S i j * scaled p S j i
  have id (i j : ι) : p i*p j*(skew S i j)^2 = t i j + t j i := by
    simp only [skew,t,scaled,mul_comm (p j) (p i)]
    conv_lhs => rw [←Real.sq_sqrt (mul_nonneg (hn i) (hn j))]
    ring
  have K : (∑ i, ∑ j, t j i) = ∑ i, ∑ j, t i j := Finset.sum_comm
  simp only [normSq,id,Finset.sum_add_distrib,K]
  simp only [t, Matrix.trace, diag_apply,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_sub_distrib]
  ring

theorem projected_bochner (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (v : ι → ℝ) (Y : Tab) (l : ℝ) :
    let A := scaled p (cent p Y)
    bochner (2*l) A = (2+2*l) * trace (Aᵀ*A) -
      normSq p (step v Y) + normSq p (proj p (step v Y)) := by
  dsimp only
  rw [scalar_loss hp, loss_trace hn]
  unfold bochner
  ring

theorem variance_half (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i) (u : ι → ℝ) :
    2 * normSq p (fun i j => u i-u j) ≤ ∑ i, (u i)^2 := by
  classical
  let L (i j : ι) := if i=j then 0 else p i*p j*(u i)^2
  have B (i j : ι) :
      p i*p j*(u i-u j)^2 ≤ 2*(L i j + L j i) := by
    by_cases h : i = j
    · simp [L,h]
    · simp only [L,ite_eq_right h,ite_eq_right (Ne.symm h)]
      nlinarith only [mul_nonneg (mul_nonneg (hn i) (hn j)) (sq_nonneg (u i+u j))]
  have U (i : ι) : 4*(∑ j, L i j) ≤ u i^2 := by
    have H (j : ι) : L i j = p i*p j*(u i)^2 -
        (if j=i then p i*p i*(u i)^2 else 0) := by
      by_cases h : i=j
      · simp [L,h]
      · simp [L,h,Ne.symm h]
    simp only [H,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      ←Finset.sum_mul,←Finset.mul_sum,hp]
    nlinarith only [mul_nonneg (sq_nonneg (1-2*p i)) (sq_nonneg (u i))]
  have sb := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => B i j))
  have su := Finset.sum_le_sum (s := Finset.univ) (fun i _ => U i)
  have sw : (∑ i, ∑ j, L j i) = ∑ i, ∑ j, L i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,sw] at sb su
  unfold normSq
  linarith

#print axioms centered
#print axioms circulation
#print axioms cycle_decomposition
#print axioms orthogonal
#print axioms projection_loss
#print axioms scalar_loss
#print axioms loss_trace
#print axioms projected_bochner
#print axioms variance_half
end WinterTriangle
end
end

/- Source file Formal/Lean/WinterVolume.lean -/
section
/-!
Scalar Bochner, pair projection, and a Hilbert-space argument.
The only range condition is that a vector orthogonal to the operator
on its core is constant. A sufficient condition for that statement
is proved below. All pair energies and masses use the same measure.
-/
noncomputable section
open MeasureTheory Filter Topology Submodule WinterTriangle WinterGaussian
  WinterInterface Matrix
open scoped RealInnerProductSpace
namespace WinterVolume
variable {J Ω : Type} [Fintype J] [MeasurableSpace Ω]

def curv (p : J → ℝ) (Y : J → J → ℝ) :=
  let A := scaled p (cent p Y)
  2 * Matrix.trace (Aᵀ*A)

theorem loss_bound {p : J → ℝ} (hp : ∑ j, p j = 1) (hn : ∀ i, 0 ≤ p i)
    (v : J → ℝ) (Y : J → J → ℝ) :
    normSq p (step v Y) ≤ curv p Y + normSq p (proj p (step v Y)) := by
  let A := scaled p (cent p Y)
  have he := projected_bochner hp hn v Y 0
  have hn := matrix_square (l := 0) le_rfl A 0 (fun _ _ => rfl)
  simp only [zero_mul,Matrix.trace_zero,mul_zero,add_zero] at hn
  change _ ≤ 2 * Matrix.trace (Aᵀ*A) + _
  change bochner (2 * 0) A = (2+2*0) * Matrix.trace (Aᵀ*A) - _ + _ at he
  rw [mul_zero] at he
  linarith

/-- Scalar Bochner before projecting the pairs. The nonnegative
remainder is the sum of the squared Hilbert-Schmidt Hessian norms. -/
structure Scalar (J Ω : Type) [Fintype J] [MeasurableSpace Ω] (G Q : ℝ) where
  μ : Measure Ω
  p : Ω → J → ℝ
  v : Ω → J → ℝ
  Y : Ω → J → J → ℝ
  hess : ℝ
  nonneg : 0 ≤ hess
  prob : ∀ᵐ x ∂μ, (∑ j, p x j) = 1 ∧ ∀ j, 0 ≤ p x j
  iwhole : Integrable (fun x => normSq (p x) (step (v x) (Y x))) μ
  icurv : Integrable (fun x => curv (p x) (Y x)) μ
  iproj : Integrable (fun x => normSq (p x) (proj (p x) (step (v x) (Y x)))) μ
  scalar : (∫ x, normSq (p x) (step (v x) (Y x)) ∂μ) =
    G + hess + ∫ x, curv (p x) (Y x) ∂μ
  norm : Q = ∫ x, normSq (p x) (proj (p x) (step (v x) (Y x))) ∂μ

theorem gain {G Q : ℝ} (s : Scalar J Ω G Q) : G + s.hess ≤ Q := by
  have e := integral_mono_ae s.iwhole (s.icurv.add s.iproj) (by
    filter_upwards [s.prob] with x hx
    exact loss_bound hx.1 hx.2 (s.v x) (s.Y x))
  simp only [Pi.add_apply] at e
  rw [s.scalar,integral_add s.icurv s.iproj,← s.norm] at e
  linarith

section
variable {D H G C : Type} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem duality (T : D →ₗ[ℝ] H) (K : C → H) (grad : D → G) (f : H) (g : G)
    (kernel : ∀ z, (∀ u, ⟪z,T u⟫ = 0) → ∃ c, K c = z)
    (green : ∀ u, ⟪f,T u⟫ = ⟪g,grad u⟫)
    (coercive : ∀ u, ‖grad u‖^2 ≤ ‖T u‖^2) :
    ∃ c, ‖f + K c‖^2 ≤ ‖g‖^2 := by
  let N := T.rangeᗮ
  let z := N.starProjection f
  have hz : z ∈ T.rangeᗮ := N.starProjection_apply_mem f
  obtain ⟨c,hc⟩ := kernel (-z) (fun u =>
    (T.range.mem_orthogonal' _).mp (N.neg_mem hz) _ (LinearMap.mem_range_self T u))
  refine ⟨c,?_⟩
  rw [hc,← sub_eq_add_neg]
  have hw : f-z ∈ closure (↑T.range : Set H) := by
    rw [← T.range.topologicalClosure_coe]
    change f-z ∈ T.range.topologicalClosure
    rw [← T.range.orthogonal_orthogonal_eq_closure]
    exact sub_starProjection_mem_orthogonal f
  have bound : (↑T.range : Set H) ⊆ {y | ⟪f-z,y⟫ ≤ ‖g‖ * ‖y‖} := by
    rintro y ⟨u,rfl⟩
    change ⟪f-z,T u⟫ ≤ ‖g‖ * ‖T u‖
    rw [inner_sub_left,(T.range.mem_orthogonal' _).mp hz _ (LinearMap.mem_range_self T u),
      sub_zero,green]
    have hu := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (coercive u)
    exact (le_abs_self _).trans ((norm_inner_le_norm (𝕜 := ℝ) g (grad u)).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
  have hc : ⟪f-z,f-z⟫ ≤ ‖g‖ * ‖f-z‖ := closure_minimal bound
    (isClosed_le (continuous_const.inner continuous_id)
      (continuous_const.mul continuous_norm)) hw
  rw [real_inner_self_eq_norm_sq] at hc
  nlinarith [sq_nonneg (‖g‖ - ‖f-z‖)]
#print axioms gain
#print axioms duality

/-- A sufficient criterion for the nullspace hypothesis.
e n subtracts the weighted constant from a finite-mode reconstruction.
The discarded modes of T have small norm relative to its retained modes,
and its finite compression is injective. No inverse or approximate
Poisson solutions are assumed. -/
structure Modes (T : D →ₗ[ℝ] H) (K : C → H) where
  F : ℕ → Type
  [add : ∀ n, AddCommGroup (F n)]
  [mod : ∀ n, Module ℝ (F n)]
  [fd : ∀ n, FiniteDimensional ℝ (F n)]
  P : ∀ n, H →ₗ[ℝ] F n
  J : ∀ n, F n →ₗ[ℝ] D
  e : ∀ n, F n → H
  δ : ℕ → ℝ
  small : Tendsto δ atTop (𝓝 0)
  fourier : ∀ z, ∃ c, Tendsto (fun n => e n (P n z)) atTop (𝓝 (z - K c))
  constants : ∀ c u, ⟪K c,T u⟫ = 0
  stability : ∀ᶠ n in atTop, ∀ x : F n, P n (T (J n x)) = 0 → x = 0
  tail : ∀ᶠ n in atTop, ∀ x : F n,
    ‖T (J n x) - e n (P n (T (J n x)))‖ ≤ δ n * ‖e n (P n (T (J n x)))‖

attribute [local instance] Modes.add Modes.mod Modes.fd

omit [CompleteSpace H] in
theorem modes_kernel {T : D →ₗ[ℝ] H} {K : C → H} (M : Modes T K)
    (z : H) (hz : ∀ u, ⟪z,T u⟫ = 0) : ∃ c, K c = z := by
  obtain ⟨c,hc⟩ := M.fourier z
  have eq : ‖z - K c‖^2 ≤ 0 := by
    have left : Tendsto (fun n => ⟪z - K c,M.e n (M.P n z)⟫) atTop
        (𝓝 (‖z-K c‖^2)) := by
      rw [← real_inner_self_eq_norm_sq]
      exact tendsto_const_nhds.inner hc
    have right : Tendsto (fun n => ‖z - K c‖ * (M.δ n * ‖M.e n (M.P n z)‖))
        atTop (𝓝 0) := by
      simpa using (M.small.mul hc.norm).const_mul ‖z-K c‖
    refine le_of_tendsto_of_tendsto left right ?_
    filter_upwards [M.stability,M.tail] with n hn ht
    let B : M.F n →ₗ[ℝ] M.F n := (M.P n).comp (T.comp (M.J n))
    have inj : Function.Injective B := by
      intro x y heq
      apply sub_eq_zero.mp
      apply hn
      change B (x-y) = 0
      rw [map_sub,heq,sub_self]
    obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp inj (M.P n z)
    change M.P n (T (M.J n x)) = M.P n z at hx
    specialize ht x
    rw [hx, norm_sub_rev] at ht
    have orth : ⟪z-K c,T (M.J n x)⟫ = 0 := by
      rw [inner_sub_left,hz,M.constants,sub_self]
    have he := norm_inner_le_norm (𝕜 := ℝ) (z-K c) (M.e n (M.P n z) - T (M.J n x))
    rw [inner_sub_right,orth,sub_zero,Real.norm_eq_abs] at he
    exact (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _)))
  exact ⟨c,(sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖z - K c‖ = 0))).symm⟩
#print axioms modes_kernel
end

/-- Representation on an operator core. In the cube argument H is
the weighted L² space of differences and G its gradient counterpart.
D contains the smooth Neumann tests. The last two fields identify
the norms, not any comparison between them. -/
structure Core (J Ω C : Type) [Fintype J] [MeasurableSpace Ω]
    (cost : C → ℝ) (energy : ℝ) where
  D : Type
  H : Type
  G : Type
  [addD : AddCommGroup D]
  [modD : Module ℝ D]
  [addH : NormedAddCommGroup H]
  [innerH : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  [addG : NormedAddCommGroup G]
  [innerG : InnerProductSpace ℝ G]
  T : D →ₗ[ℝ] H
  K : C → H
  grad : D → G
  f : H
  g : G
  scalar : ∀ u, Scalar J Ω (‖grad u‖^2) (‖T u‖^2)
  green : ∀ u, ⟪f,T u⟫ = ⟪g,grad u⟫
  modes : Modes T K
  target : ∀ c, cost c = ‖f + K c‖^2
  gradient : energy = ‖g‖^2

attribute [local instance] Core.addD Core.modD Core.addH Core.innerH Core.complete
  Core.addG Core.innerG

variable {C : Type}
theorem cube {q : C → ℝ} {a : ℝ} (B : Core J Ω C q a) :
    ∃ c, q c ≤ a := by
  have hc (u : B.D) : ‖B.grad u‖^2 ≤ ‖B.T u‖^2 :=
    (le_add_of_nonneg_right (B.scalar u).nonneg).trans (gain (B.scalar u))
  obtain ⟨c,h⟩ := duality B.T B.K B.grad B.f B.g (modes_kernel B.modes) B.green hc
  exact ⟨c,(le_of_eq (B.target c)).trans (h.trans (le_of_eq B.gradient.symm))⟩
#print axioms cube

open WinterFluxLimit
variable {X E : Type} [MeasurableSpace X] [Fintype E]
    [AddCommGroup C] [Module ℝ C]

structure Exhaust (X : Type) [MeasurableSpace X] where
  s : ℕ → Set X
  meas : ∀ n, MeasurableSet (s n)
  mono : Monotone s
  covers : (⋃ n, s n) = Set.univ

theorem Exhaust.limit (R : Exhaust X) {μ : Measure X} {g : X → ℝ} (hi : Integrable g μ) :
    Tendsto (fun n => ∫ x in R.s n, g x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  simpa only [R.covers,Measure.restrict_univ] using
    tendsto_setIntegral_of_monotone R.meas R.mono hi.integrableOn

/-- Pass to an increasing exhaustion, without a lower bound on
the limiting graph Laplacian. This step also allows null edges. -/
theorem exhaustion (R : Exhaust X) (d : C →ₗ[ℝ] E → ℝ) (ν : E → Measure X)
    (F B : E → X → ℝ) (fin : ∀ e, IsFiniteMeasure (ν e))
    (i : ∀ e, Integrable (F e) (ν e))
    (j : ∀ e, Integrable (fun x => F e x^2) (ν e))
    (k : ∀ e, Integrable (B e) (ν e))
    (h : ∀ n, ∃ c, (∑ e, ∫ x in R.s n, (F e x+d c e)^2 ∂ν e) ≤
      ∑ e, ∫ x in R.s n, B e x ∂ν e) :
    ∃ c, (∑ e, ∫ x, (F e x+d c e)^2 ∂ν e) ≤ ∑ e, ∫ x, B e x ∂ν e := by
  obtain ⟨c,cen,_⟩ := WinterCenter.centered_min d fin i j
  let G := fun e x => F e x + d c e
  have ig (e : E) : Integrable (G e) (ν e) := by
    let _ := fin e
    exact (i e).add (integrable_const _)
  have jg (e : E) : Integrable (fun x => G e x^2) (ν e) := by
    let _ := fin e
    have eq : (fun x => G e x ^ 2) =
        fun x => F e x^2 + F e x * (2*d c e) + (d c e)^2 := by funext x; unfold G; ring
    rw [eq]
    exact ((j e).add ((i e).mul_const _)).add (integrable_const _)
  have io (e : E) : Integrable (fun _ => (1:ℝ)) (ν e) := by
    let _ := fin e
    exact integrable_const _
  have hx (e : E) (n : ℕ) (t : ℝ) :=
    let _ := fin e
    expand_cost ((ν e).restrict (R.s n)) (ig e).restrict (jg e).restrict t
  refine ⟨c,pass d (fun e => R.limit (io e)) (fun e => R.limit (ig e))
    (fun e => R.limit (jg e)) ?_ ?_ cen
    (tendsto_finsetSum Finset.univ fun e _ => R.limit (k e)) ?_⟩
  · intro e
    by_cases hz : ν e = 0
    · simp [hz]
    · let _ := fin e
      let _ : NeZero (ν e) := ⟨hz⟩
      left
      simp [integral_const]
  · intro e n t
    rw [hx e n t]
    exact integral_nonneg (fun _ => sq_nonneg _)
  · intro n
    obtain ⟨u,hu⟩ := h n
    refine ⟨u-c,(le_of_eq ?_).trans hu⟩
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hx]
    simp only [G,map_sub,Pi.sub_apply,add_add_sub_cancel]
#print axioms exhaustion

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [BorelSpace X]
    [DecidableEq E] {V Y : Type} [MeasurableSpace Y]
    {μ : E → Measure X} {r : E → X} {h : E → X → ℝ}
open WinterTangential

set_option maxHeartbeats 1500000 in
/-- The domain index t is exhausted before the layer limit n
and the tangential limit m. This constructs the volume field. -/
def assemble (d : C →ₗ[ℝ] E → ℝ)
    (A : ∀ a, Chart V Y (μ a))
    (S : E → X → ℝ) (z : E → X) (R : Exhaust X)
    (smooth : ∀ a, ContDiff ℝ 1 (S a))
    (smooth_h : ∀ a, ContDiff ℝ 1 (h a))
    (good : ∀ a, ∀ᵐ x ∂μ a, wins S a x ∧ project r z a x = x)
    (square : ∀ m a, Admissible (A a) (fun x => test S r z h m a x ^ 2))
    (grad : ∀ m a, Admissible (A a) (energy (test S r z h m a)))
    (cubes : ∀ m n t : ℕ, Core J Ω C
      (fun c => ∑ a, ∫ x in R.s t, (test S r z h m a x + d c a)^2 ∂(A a).ν n)
      (∑ a, ∫ x in R.s t, energy (test S r z h m a) x ∂(A a).ν n)) :
    Input V Y d μ r h := by
  have lin (m : ℕ) (a : E) : Admissible (A a) (test S r z h m a) :=
    WinterCenter.linear_admissible (A a)
      (extend_C1 S _ smooth (proj_smooth r z) m (smooth_h a)).continuous
      (square m a)
  refine ⟨A,S,z,smooth,good,fun a => WinterCenter.mass_admissible (A a),lin,square,grad,?_⟩
  intro m n
  exact exhaustion R d (fun a => (A a).ν n) (test S r z h m)
    (fun a => energy (test S r z h m a))
    (fun a => (A a).finite n) (fun a => (lin m a).1 n)
    (fun a => (square m a).1 n) (fun a => (grad m a).1 n)
    (fun t => cube (cubes m n t))
#print axioms assemble
end WinterVolume
end
end

/- Source file Formal/Lean/WinterPolar.lean -/
section

/-! Polarisation on an actual finite family of interface measures.
Centring is needed only for h. We use a linear support of the
integrated square, independently of the chosen constants at h+t*k. -/
noncomputable section
open MeasureTheory Filter Topology WinterInterface InnerProductSpace
open scoped RealInnerProductSpace
namespace WinterPolar

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def perturb (h k : X → ℝ) (t : ℝ) (x : X) := h x + t * k x

theorem perturb_c1 {h k : X → ℝ} (hh : ContDiff ℝ 1 h)
    (hk : ContDiff ℝ 1 k) (t : ℝ) : ContDiff ℝ 1 (perturb h k t) :=
  hh.add (contDiff_const.mul hk)

theorem perturb_deriv {h k : X → ℝ} (hh : ContDiff ℝ 1 h)
    (hk : ContDiff ℝ 1 k) (t : ℝ) (x : X) :
    fderiv ℝ (perturb h k t) x = fderiv ℝ h x + t • fderiv ℝ k x :=
  ((hh.differentiable one_ne_zero x).hasFDerivAt.fun_add
    ((hk.differentiable one_ne_zero x).hasFDerivAt.const_mul t)).fderiv

theorem affine_c1 {h : X → ℝ} {v : X} {b : ℝ} (ha : ∀ x, h x = ⟪v,x⟫ + b) :
    ContDiff ℝ 1 h := by
  have eq : h = fun x => innerSL ℝ v x + b := funext ha
  rw [eq]
  exact (innerSL ℝ v).contDiff.add contDiff_const

theorem affine_deriv {h : X → ℝ} {v : X} {b : ℝ} (ha : ∀ x, h x = ⟪v,x⟫ + b) (x : X) :
    fderiv ℝ h x = innerSL ℝ v := by
  have eq : h = fun x => innerSL ℝ v x + b := funext ha
  rw [eq]
  exact ((innerSL ℝ v).hasFDerivAt.add_const b).fderiv

theorem tang_twice (r x : X) : tang r (tang r x) = tang r x := by
  by_cases hr : r = 0
  · simp [hr,tang_apply]
  have no : ⟪r,tang r x⟫ = 0 := by
    rw [tang_apply,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hr)),sub_self]
  rw [tang_apply r (tang r x),no,zero_div,zero_smul,sub_zero]

theorem norm_dual [CompleteSpace X] (v : X) (D : X →L[ℝ] ℝ) (t : ℝ) :
    ‖innerSL ℝ v + t • D‖^2 = ‖v‖^2 + 2*t * D v + t^2 * ‖D‖^2 := by
  let w := (toDual ℝ X).symm D
  have he : innerSL ℝ w = D := by ext x; exact toDual_symm_apply
  have eq : innerSL ℝ v + t • D = innerSL ℝ (v + t • w) := by
    ext x
    simp only [add_apply,smul_apply,innerSL_apply_apply,
      inner_add_left,real_inner_smul_left,smul_eq_mul]
    rw [← innerSL_apply_apply ℝ w x,he]
  have hw : ‖w‖ = ‖D‖ := by rw [← innerSL_apply_norm ℝ w,he]
  rw [eq,innerSL_apply_norm,norm_add_sq_real,real_inner_smul_right,real_inner_comm w v,
    ← innerSL_apply_apply ℝ w v,he,norm_smul,hw,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem tangent_expand [CompleteSpace X] {h k : X → ℝ} {v : X} {b : ℝ}
    (ha : ∀ x, h x = ⟪v,x⟫ + b) (hk : ContDiff ℝ 1 k) (r : X) (t : ℝ) (x : X) :
    ‖(fderiv ℝ (perturb h k t) x).comp (tang r)‖^2 =
      (‖v‖^2 - ⟪r,v⟫^2 / ‖r‖^2) + 2*t * fderiv ℝ k x (tang r v) +
      t^2 * ‖(fderiv ℝ k x).comp (tang r)‖^2 := by
  rw [perturb_deriv (affine_c1 ha) hk,affine_deriv ha,ContinuousLinearMap.add_comp,
    ContinuousLinearMap.smul_comp,tang_dual,norm_dual,tang_norm,
    ContinuousLinearMap.comp_apply,tang_twice]

variable [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {h k : X → ℝ}

omit [InnerProductSpace ℝ X] [IsFiniteMeasure μ] in
theorem mul_integrable (hh : Continuous h) (hk : Continuous k)
    (ih : Integrable (fun x => h x ^ 2) μ) (ik : Integrable (fun x => k x ^ 2) μ) :
    Integrable (fun x => h x * k x) μ := by
  refine (ih.add ik).mono' (hh.mul hk).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,Pi.add_apply,abs_le]
  constructor <;> nlinarith [sq_nonneg (h x + k x),sq_nonneg (h x - k x)]

omit [InnerProductSpace ℝ X] in
theorem lin_integrable (hh : Continuous h)
    (ih : Integrable (fun x => h x ^ 2) μ) : Integrable h μ := by
  refine ((integrable_const (μ := μ) (1:ℝ)).add ih).mono' hh.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,Pi.add_apply,abs_le]
  constructor <;> nlinarith [sq_nonneg (h x + 1),sq_nonneg (h x - 1)]

omit [InnerProductSpace ℝ X] [IsFiniteMeasure μ] in
theorem sq_integrable (hh : Continuous h) (hk : Continuous k)
    (ih : Integrable (fun x => h x ^ 2) μ) (ik : Integrable (fun x => k x ^ 2) μ)
    (t : ℝ) : Integrable (fun x => perturb h k t x ^ 2) μ := by
  refine ((ih.add (ik.const_mul (t^2))).const_mul 2).mono'
    ((hh.add (continuous_const.mul hk)).pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Pi.add_apply,← mul_pow]
  exact add_sq_le
#print axioms WinterPolar.tangent_expand

omit [InnerProductSpace ℝ X] in
theorem support (hh : Continuous h) (hk : Continuous k)
    (ih : Integrable (fun x => h x ^ 2) μ) (ik : Integrable (fun x => k x ^ 2) μ)
    (t c : ℝ) :
    (∫ x, h x^2 ∂μ) + (2*t) * (∫ x, h x * k x ∂μ) + 2 * ((∫ x, h x ∂μ) * c) ≤
      ∫ x, (perturb h k t x + c)^2 ∂μ := by
  have i := mul_integrable hh hk ih ik
  have j := lin_integrable hh ih
  have jf := sq_integrable hh hk ih ik t
  have jp : Continuous (perturb h k t) := hh.add (continuous_const.mul hk)
  have ja := sq_integrable jp continuous_const jf (integrable_const (1^2)) c
  have ii : Integrable (fun x => h x^2 + 2*t*(h x*k x)) μ := ih.add (i.const_mul _)
  have ib : Integrable (fun x => 2 * (h x * c)) μ := (j.mul_const c).const_mul 2
  rw [← integral_mul_const,← integral_const_mul 2,← integral_const_mul (2*t),
      ← integral_add ih (i.const_mul _),← integral_add ii ib]
  apply integral_mono (ii.add ib)
  · simpa only [perturb,mul_one] using ja
  · intro x
    dsimp only [perturb,Pi.add_apply]
    nlinarith [sq_nonneg (t*k x+c)]

omit [IsFiniteMeasure μ] in
theorem tangent_integrable (hk : ContDiff ℝ 1 k) (ie : Integrable (energy k) μ)
    (r : X) : Integrable (fun x => ‖(fderiv ℝ k x).comp (tang r)‖^2) μ := by
  have hc := (hk.continuous_fderiv one_ne_zero).clm_comp (continuous_const (y := tang r))
  refine ie.mono' (hc.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((fderiv ℝ k x).opNorm_comp_le (tang r)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (tang_contract r))) _

theorem cross_integrable (hk : ContDiff ℝ 1 k) (ie : Integrable (energy k) μ)
    (v : X) : Integrable (fun x => fderiv ℝ k x v) μ := by
  have hc := (hk.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  refine (ie.add (integrable_const (‖v‖^2))).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x
  apply ((fderiv ℝ k x).le_opNorm v).trans
  rw [Pi.add_apply,energy]
  nlinarith [sq_nonneg (‖fderiv ℝ k x‖ - ‖v‖)]

omit [IsFiniteMeasure μ] in
theorem perturbed_energy (hh : ContDiff ℝ 1 h) (hk : ContDiff ℝ 1 k)
    (ih : Integrable (energy h) μ) (ik : Integrable (energy k) μ)
    (t : ℝ) : Integrable (energy (perturb h k t)) μ := by
  refine ((ih.add (ik.const_mul (t^2))).const_mul 2).mono'
    ((((perturb_c1 hh hk t).continuous_fderiv one_ne_zero).norm).pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  simp only [energy,Real.norm_eq_abs,perturb_deriv hh hk,
    Pi.add_apply]
  rw [abs_of_nonneg (sq_nonneg _)]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  apply add_sq_le.trans
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem tangent_integral [CompleteSpace X] {v : X} {b : ℝ}
    (ha : ∀ x, h x = ⟪v,x⟫ + b) (hk : ContDiff ℝ 1 k) (ie : Integrable (energy k) μ)
    (r : X) (t : ℝ) :
    (∫ x, ‖(fderiv ℝ (perturb h k t) x).comp (tang r)‖^2 ∂μ) =
      μ.real Set.univ * (‖v‖^2 - ⟪r,v⟫^2 / ‖r‖^2) +
      (2*t) * (∫ x, fderiv ℝ k x (tang r v) ∂μ) +
      t^2 * (∫ x, ‖(fderiv ℝ k x).comp (tang r)‖^2 ∂μ) := by
  have j := (cross_integrable hk ie (tang r v)).const_mul (2*t)
  have q := (tangent_integrable hk ie r).const_mul (t^2)
  have i : Integrable (fun x => (‖v‖^2 - ⟪r,v⟫^2 / ‖r‖^2) +
      2*t * fderiv ℝ k x (tang r v)) μ := (integrable_const _).add j
  simp_rw [tangent_expand ha hk]
  rw [integral_add i q,integral_add (integrable_const _) j,
      integral_const,integral_const_mul,integral_const_mul,smul_eq_mul]

#print axioms WinterPolar.support
#print axioms WinterPolar.tangent_integral

section
variable [CompleteSpace X] {C E V Y : Type} [AddCommGroup C] [Module ℝ C]
  [Fintype E] [DecidableEq E] [MeasurableSpace Y]
  {d : C →ₗ[ℝ] E → ℝ} {ν : E → Measure X}
  {r v : E → X} {b : E → ℝ} {f g : E → X → ℝ}

/-- The linear coefficient is independent of the constants chosen by
the perturbed minimisation. This also applies off the equality locus. -/
theorem estimate (ha : ∀ a x, f a x = ⟪v a,x⟫ + b a)
    (hg : ∀ a, ContDiff ℝ 1 (g a))
    (i : ∀ a, Integrable (fun x => f a x^2) (ν a))
    (j : ∀ a, Integrable (fun x => g a x^2) (ν a))
    (k : ∀ a, Integrable (energy (g a)) (ν a))
    (center : ∀ c, ∑ a, (∫ x, f a x ∂ν a) * d c a = 0)
    (t : ℝ) (I : Input V Y d ν r (fun a => perturb (f a) (g a) t)) :
    0 ≤ ((∑ a, (ν a).real Set.univ * (‖v a‖^2 - ⟪r a,v a⟫^2 / ‖r a‖^2)) -
          ∑ a, ∫ x, f a x^2 ∂ν a) +
        2*t*((∑ a, ∫ x, fderiv ℝ (g a) x (tang (r a) (v a)) ∂ν a) -
          ∑ a, ∫ x, f a x * g a x ∂ν a) +
        t^2*(∑ a, ∫ x, ‖(fderiv ℝ (g a) x).comp (tang (r a))‖^2 ∂ν a) := by
  let _ : ∀ a, IsFiniteMeasure (ν a) := fun a => (I.A a).fin
  have hf (a : E) := affine_c1 (ha a)
  have he (a : E) : Integrable (energy (f a)) (ν a) := by
    unfold energy
    simp_rw [affine_deriv (ha a)]
    exact integrable_const _
  have hs (a : E) := sq_integrable (hf a).continuous (hg a).continuous (i a) (j a) t
  have ht (a : E) := perturb_c1 (hf a) (hg a) t
  obtain ⟨c,_,hu⟩ := WinterCenter.minimum d I ht
    (fun a => lin_integrable (ht a).continuous (hs a)) hs
    (fun a => perturbed_energy (hf a) (hg a) (he a) (k a) t)
  have low := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    support (hf a).continuous (hg a).continuous (i a) (j a) t (d c a))
  have hi := low.trans hu
  simp only [tangent_integral (ha _) (hg _) (k _),Finset.sum_add_distrib,
    ← Finset.mul_sum,center c,mul_zero,add_zero] at hi
  linarith

theorem stationary {A B : ℝ} (pos : 0 ≤ B)
    (h : ∀ t : ℝ, 0 ≤ 2*t*A + t^2*B) : A = 0 := by
  have hn := h (-A/(B+1))
  have hp : 0 < B+1 := by linarith
  field_simp at hn
  nlinarith [mul_nonneg pos (sq_nonneg A)]

theorem identity (ha : ∀ a x, f a x = ⟪v a,x⟫ + b a)
    (hg : ∀ a, ContDiff ℝ 1 (g a))
    (i : ∀ a, Integrable (fun x => f a x^2) (ν a))
    (j : ∀ a, Integrable (fun x => g a x^2) (ν a))
    (k : ∀ a, Integrable (energy (g a)) (ν a))
    (center : ∀ c, ∑ a, (∫ x, f a x ∂ν a) * d c a = 0)
    (eq : (∑ a, (ν a).real Set.univ * (‖v a‖^2 - ⟪r a,v a⟫^2 / ‖r a‖^2)) =
       ∑ a, ∫ x, f a x^2 ∂ν a)
    (I : ∀ t, Input V Y d ν r (fun a => perturb (f a) (g a) t)) :
    (∑ a, ∫ x, fderiv ℝ (g a) x (tang (r a) (v a)) ∂ν a) =
      ∑ a, ∫ x, f a x * g a x ∂ν a := by
  apply sub_eq_zero.mp
  refine stationary (B := ∑ a, ∫ x, ‖(fderiv ℝ (g a) x).comp (tang (r a))‖^2 ∂ν a)
    (Finset.sum_nonneg fun a _ => integral_nonneg fun _ => sq_nonneg _) ?_
  intro t
  simpa only [eq,sub_self,zero_add] using estimate ha hg i j k center t (I t)
end
#print axioms WinterPolar.estimate
#print axioms WinterPolar.identity
end WinterPolar
end
end
