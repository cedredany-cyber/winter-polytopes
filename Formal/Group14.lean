module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Group13
public import Formal.Group09
public import Formal.Group11
public import Formal.Group12
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/- Source file Formal/Lean/WinterBounds.lean -/
section

/-! Compact tests remain bounded with bounded derivatives after the
interface cut-off, although the extensions need not have compact support. -/
noncomputable section
open Real MeasureTheory Filter Topology WinterInterface WinterTangential WinterWedge
open scoped RealInnerProductSpace
namespace WinterBounds
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}

structure Bounded (f : X → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  val : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M
  grad : ∃ M : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ M

theorem compact (hf : ContDiff ℝ 1 f) (s : HasCompactSupport f) : Bounded f :=
  ⟨hf,s.exists_bound_of_continuous hf.continuous,
    (s.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)⟩

theorem Bounded.d (hf : Bounded f) (x : X) :
    HasFDerivAt f (fderiv ℝ f x) x := (hf.smooth.differentiable one_ne_zero x).hasFDerivAt

theorem Bounded.const (b : ℝ) : Bounded (fun _ : X => b) := by
  refine ⟨contDiff_const,⟨‖b‖,fun _ => le_rfl⟩,0,fun x => ?_⟩
  rw [(hasFDerivAt_const b x).fderiv,norm_zero]

theorem Bounded.add (hf : Bounded f) (hg : Bounded g) : Bounded (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf.val
  obtain ⟨b,hb⟩ := hg.val
  obtain ⟨c,hc⟩ := hf.grad
  obtain ⟨d,hd⟩ := hg.grad
  refine ⟨hf.smooth.add hg.smooth,⟨a+b,fun x =>
    (norm_add_le _ _).trans (add_le_add (ha x) (hb x))⟩,c+d,fun x => ?_⟩
  rw [((hf.d x).fun_add (hg.d x)).fderiv]
  exact (norm_add_le _ _).trans (add_le_add (hc x) (hd x))

theorem Bounded.mul (hf : Bounded f) (hg : Bounded g) : Bounded (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := hf.val
  obtain ⟨b,hb⟩ := hg.val
  obtain ⟨c,hc⟩ := hf.grad
  obtain ⟨d,hd⟩ := hg.grad
  refine ⟨hf.smooth.mul hg.smooth,⟨a*b,fun x => ?_⟩,a*d+b*c,fun x => ?_⟩
  · rw [norm_mul]
    exact mul_le_mul (ha x) (hb x) (norm_nonneg _) ((norm_nonneg _).trans (ha x))
  rw [((hf.d x).fun_mul (hg.d x)).fderiv]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  exact add_le_add
    (mul_le_mul (ha x) (hd x) (norm_nonneg _) ((norm_nonneg _).trans (ha x)))
    (mul_le_mul (hb x) (hc x) (norm_nonneg _) ((norm_nonneg _).trans (hb x)))

theorem Bounded.sub (hf : Bounded f) (hg : Bounded g) : Bounded (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((Bounded.const (-1)).mul hg)

theorem Bounded.comp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : X → Y} {v : Y → ℝ} (hv : Bounded v)
    (hu : ContDiff ℝ 1 u) (hb : ∃ M, ∀ x, ‖fderiv ℝ u x‖ ≤ M) :
    Bounded (fun x => v (u x)) := by
  obtain ⟨a,ha⟩ := hv.val
  obtain ⟨b,hb'⟩ := hv.grad
  obtain ⟨c,hc⟩ := hb
  refine ⟨hv.smooth.comp hu,⟨a,fun x => ha (u x)⟩,b*c,fun x => ?_⟩
  change ‖fderiv ℝ (v ∘ u) x‖ ≤ _
  rw [((hv.d _).comp x (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hb' _) (hc _) (norm_nonneg _) ((norm_nonneg _).trans (hb' (u x))))

theorem transition : Bounded smoothTransition := by
  refine ⟨smoothTransition.contDiff,⟨1,fun x => ?_⟩,?_⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg (smoothTransition.nonneg _)]
    exact smoothTransition.le_one _
  have compact : HasCompactSupport (fderiv ℝ smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := 0) (b := 1)) fun x hx => ?_
    rcases (not_and_or.mp hx) with hx | hx
    · have h : smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
        (gt_mem_nhds (not_le.mp hx)).mono fun _ hz => smoothTransition.zero_of_nonpos hz.le
      rw [h.fderiv_eq,(hasFDerivAt_const 0 x).fderiv]
    · have h : smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
        (lt_mem_nhds (not_le.mp hx)).mono fun _ hz => smoothTransition.one_of_one_le hz.le
      rw [h.fderiv_eq,(hasFDerivAt_const 1 x).fderiv]
  exact compact.exists_bound_of_continuous
    ((show ContDiff ℝ 1 smoothTransition from smoothTransition.contDiff).continuous_fderiv one_ne_zero)

variable {E : Type}
theorem sum (s : Finset E) (u : E → X → ℝ) (hu : ∀ a, Bounded (u a)) :
    Bounded (fun x => ∑ a ∈ s, u a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Bounded.const (X:=X) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hu a).add ih

theorem prod (s : Finset E) (u : E → X → ℝ) (hu : ∀ a, Bounded (u a)) :
    Bounded (fun x => ∏ a ∈ s, u a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (Bounded.const (X:=X) 1)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hu a).mul ih

variable [Fintype E] [DecidableEq E] {S : E → X → ℝ}

theorem cutoff (hc : ∀ a, ContDiff ℝ 1 (S a))
    (hb : ∀ a, ∃ M, ∀ x, ‖fderiv ℝ (S a) x‖ ≤ M) (m : ℕ) (a : E) :
    Bounded (cut S m a) := by
  unfold cut
  apply prod
  intro j
  apply transition.comp (contDiff_const.mul ((hc a).sub (hc j)))
  obtain ⟨u,hu⟩ := hb a
  obtain ⟨v,hv⟩ := hb j
  refine ⟨‖rate m‖ * (u+v),fun x => ?_⟩
  have ha := ((hc a).differentiable one_ne_zero x).hasFDerivAt
  have hj := ((hc j).differentiable one_ne_zero x).hasFDerivAt
  rw [((ha.fun_sub hj).const_mul (rate m)).fderiv,norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hu x) (hv x)))
    (norm_nonneg _)
#print axioms WinterBounds.transition
#print axioms WinterBounds.cutoff

end WinterBounds
namespace WinterBounds
open WinterPolar
variable {X E V Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype E] [DecidableEq E] {S : E → X → ℝ} {f g : X → ℝ}

theorem extension (hs : ∀ a, ContDiff ℝ 1 (S a))
    (hb : ∀ a, ∃ M, ∀ x, ‖fderiv ℝ (S a) x‖ ≤ M)
    (r z : E → X) (m : ℕ) (hg : Bounded g) :
    Bounded (WinterTangential.extend S (project r z) m g) := by
  unfold WinterTangential.extend
  apply hg.add
  apply sum
  intro a
  apply (cutoff hs hb m a).mul
  refine Bounded.sub (hg.comp (proj_smooth r z a) ?_) hg
  refine ⟨‖tang (r a)‖,fun x => ?_⟩
  unfold project
  rw [((tang (r a)).hasFDerivAt.add_const (z a)).fderiv]

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem extend_perturb (S : E → X → ℝ) (P : E → X → X) (m : ℕ)
    (f g : X → ℝ) (t : ℝ) :
    WinterTangential.extend S P m (perturb f g t) =
      perturb (WinterTangential.extend S P m f) (WinterTangential.extend S P m g) t := by
  ext x
  simp only [WinterTangential.extend,perturb]
  rw [mul_add t,Finset.mul_sum,add_add_add_comm (f x) _ (t*g x),
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    {μ : Measure X} {A : Chart V Y μ}

omit [InnerProductSpace ℝ X] in
theorem bounded_integrable [IsFiniteMeasure μ] (hc : Continuous f)
    (h : ∃ M, ∀ x, ‖f x‖ ≤ M) : Integrable f μ := by
  obtain ⟨M,hM⟩ := h
  exact (integrable_const M).mono' hc.aestronglyMeasurable (Eventually.of_forall hM)

theorem Bounded.ints [IsFiniteMeasure μ] (hf : Bounded f) :
    Integrable (fun x => f x^2) μ ∧ Integrable (energy f) μ := by
  obtain ⟨a,ha⟩ := hf.val
  obtain ⟨b,hb⟩ := hf.grad
  refine ⟨bounded_integrable (hf.smooth.continuous.pow _) ⟨a^2,fun x => ?_⟩,
    bounded_integrable ((hf.smooth.continuous_fderiv one_ne_zero).norm.pow _)
      ⟨b^2,fun x => ?_⟩⟩
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ha x) _
  · rw [energy,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb x) _

omit [InnerProductSpace ℝ X] in
theorem lower (hg : Continuous g) (hf : Admissible A f) (h : ∀ x, ‖g x‖ ≤ ‖f x‖) :
    Admissible A g := by
  obtain ⟨i,H,hH,dom⟩ := hf
  refine ⟨fun n => (i n).norm.mono' hg.aestronglyMeasurable
    (Eventually.of_forall h),H,hH,?_⟩
  filter_upwards [dom] with y hy t
  apply le_trans _ (hy t)
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

theorem perturb_admissible (hf : ContDiff ℝ 1 f) (hg : Bounded g) (t : ℝ)
    (i : Admissible A (fun x => f x ^ 2)) (j : Admissible A (energy f)) :
    Admissible A (fun x => perturb f g t x ^ 2) ∧ Admissible A (energy (perturb f g t)) := by
  obtain ⟨a,ha⟩ := hg.val
  obtain ⟨b,hb⟩ := hg.grad
  have hc := perturb_c1 hf hg.smooth t
  have M := WinterCenter.mass_admissible A
  constructor
  · refine lower (hc.continuous.pow _)
      (WinterCenter.mul (WinterCenter.add i (WinterCenter.constant M ((‖t‖*a)^2))) 2) ?_
    intro x
    rw [norm_pow,Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f x) (t*g x)) 2).trans
    rw [norm_mul]
    apply add_sq_le.trans
    rw [mul_comm (2:ℝ),Real.norm_eq_abs (f x),sq_abs]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (pow_le_pow_left₀
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (ha x) (norm_nonneg _)) _)) (by norm_num)
  · refine lower ((hc.continuous_fderiv one_ne_zero).norm.pow _)
      (WinterCenter.mul (WinterCenter.add j (WinterCenter.constant M ((‖t‖*b)^2))) 2) ?_
    intro x
    simp only [energy,Real.norm_eq_abs,perturb_deriv hf hg.smooth]
    rw [abs_of_nonneg (sq_nonneg _)]
    apply le_trans _ (le_abs_self _)
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    rw [norm_smul]
    apply add_sq_le.trans
    rw [mul_comm (2:ℝ),Real.norm_eq_abs t]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (pow_le_pow_left₀
      (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)) _)) (by norm_num)
#print axioms WinterBounds.extension
#print axioms WinterBounds.perturb_admissible

variable {C : Type} {d : C → E → ℝ} {ν : E → Measure X}
  {r v : E → X} {b : E → ℝ} {h k : E → X → ℝ}

/-- The new volume inequality required for a direction k, using exactly
the old charts, pair scores, measure sequence and extensions. -/
def Volume (I : Input V Y d ν r h) (k : E → X → ℝ) : Prop :=
  ∀ (t : ℝ) (m n : ℕ), ∃ c,
    (∑ a, ∫ x, (test I.S r I.z (fun a => perturb (h a) (k a) t) m a x + d c a)^2
      ∂(I.A a).ν n) ≤
    ∑ a, ∫ x, energy (test I.S r I.z (fun a => perturb (h a) (k a) t) m a) x
      ∂(I.A a).ν n

def modified (I : Input V Y d ν r h)
    (hs : ∀ a, ∃ M, ∀ x, ‖fderiv ℝ (I.S a) x‖ ≤ M)
    (hh : ∀ a, ContDiff ℝ 1 (h a)) (hk : ∀ a, Bounded (k a))
    (vol : Volume I k) (t : ℝ) :
    Input V Y d ν r (fun a => perturb (h a) (k a) t) := by
  let H := fun a => perturb (h a) (k a) t
  have admiss (m : ℕ) (a : E) :
      Admissible (I.A a) (fun x => test I.S r I.z H m a x ^ 2) ∧
      Admissible (I.A a) (energy (test I.S r I.z H m a)) := by
    unfold test H
    rw [extend_perturb]
    exact perturb_admissible (extend_C1 I.S _ I.smooth (proj_smooth r I.z) m (hh a))
      (extension I.smooth hs r I.z m (hk a)) t (I.square m a) (I.grad m a)
  refine ⟨I.A,I.S,I.z,I.smooth,I.good,I.mass,?_,fun m a => (admiss m a).1,
    fun m a => (admiss m a).2,vol t⟩
  intro m a
  exact WinterCenter.linear_admissible (I.A a)
    (extend_C1 I.S _ I.smooth (proj_smooth r I.z) m (perturb_c1 (hh a) (hk a).smooth t)).continuous
    (admiss m a).1

theorem weak [CompleteSpace X] [AddCommGroup C] [Module ℝ C]
    {D : C →ₗ[ℝ] E → ℝ} (I : Input V Y D ν r h)
    (hs : ∀ a, ∃ M, ∀ x, ‖fderiv ℝ (I.S a) x‖ ≤ M)
    (ha : ∀ a x, h a x = ⟪v a,x⟫ + b a)
    (hi : ∀ a, Integrable (fun x => h a x^2) (ν a))
    (hk : ∀ a, Bounded (k a))
    (center : ∀ c, ∑ a, (∫ x, h a x ∂ν a) * D c a = 0)
    (eq : (∑ a, (ν a).real Set.univ * (‖v a‖^2 - ⟪r a,v a⟫^2 / ‖r a‖^2)) =
       ∑ a, ∫ x, h a x^2 ∂ν a)
    (vol : Volume I k) :
    (∑ a, ∫ x, fderiv ℝ (k a) x (tang (r a) (v a)) ∂ν a) =
      ∑ a, ∫ x, h a x * k a x ∂ν a := by
  let _ : ∀ a, IsFiniteMeasure (ν a) := fun a => (I.A a).fin
  exact WinterPolar.identity ha (fun a => (hk a).smooth) hi
    (fun a => (hk a).ints.1) (fun a => (hk a).ints.2) center eq
    (modified I hs (fun a => affine_c1 (ha a)) hk vol)
#print axioms WinterBounds.modified
#print axioms WinterBounds.weak
end WinterBounds
end
end

/- Source file Formal/Lean/WinterStar.lean -/
section

/-! A single-label test with an arbitrary orientation of all unordered
pairs. The tested label receives -ψ and the others receive zero. -/
noncomputable section
open MeasureTheory WinterInterface WinterPolar WinterBounds
open scoped RealInnerProductSpace
namespace WinterStar
variable {E V X : Type} {e f : E → V}

/-- One representative of every unordered pair of distinct labels. -/
structure Edges (e f : E → V) : Prop where
  distinct : ∀ a, e a ≠ f a
  once : ∀ i j, i ≠ j → ∃! a, (e a = i ∧ f a = j) ∨ (e a = j ∧ f a = i)

variable [Fintype E] [Fintype V] [DecidableEq V]

theorem star_sum (L : Edges e f) (i : V) (T : V → ℝ) (U : E → ℝ)
    (tail : ∀ a, e a = i → U a = T (f a))
    (head : ∀ a, f a = i → U a = T (e a))
    (other : ∀ a, e a ≠ i → f a ≠ i → U a = 0) :
    (∑ a, U a) = ∑ j ∈ Finset.univ.erase i, T j := by
  classical
  let J := Finset.univ.erase i
  let W := fun (a : E) (j : V) =>
    if (e a = i ∧ f a = j) ∨ (e a = j ∧ f a = i) then T j else 0
  have one (j : V) (hj : j ∈ J) : (∑ a, W a j) = T j := by
    obtain ⟨a,ha,uniq⟩ := L.once i j ((Finset.mem_erase.mp hj).1.symm)
    rw [Finset.sum_eq_single a]
    · exact ite_eq_left ha
    · exact fun b _ hb => ite_eq_right (fun h => hb (uniq b h))
    · simp
  have row (a : E) : U a = ∑ j ∈ J, W a j := by
    have ne := L.distinct a
    by_cases h : e a = i
    · have h' : f a ≠ i := fun hi => ne (h.trans hi.symm)
      rw [tail a h,Finset.sum_eq_single (f a)]
      · exact (ite_eq_left (Or.inl ⟨h,rfl⟩)).symm
      · intro j _ hj
        exact ite_eq_right (fun t => t.elim (fun t => hj t.2.symm) (fun t => h' t.2))
      · exact fun u => (u (Finset.mem_erase.mpr ⟨h',Finset.mem_univ _⟩)).elim
    by_cases k : f a = i
    · rw [head a k,Finset.sum_eq_single (e a)]
      · exact (ite_eq_left (Or.inr ⟨rfl,k⟩)).symm
      · intro j _ hj
        exact ite_eq_right (fun t => t.elim (fun t => h t.1) (fun t => hj t.1.symm))
      · exact fun u => (u (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)).elim
    rw [other a h k]
    exact (Finset.sum_eq_zero fun j _ =>
      ite_eq_right (fun t => t.elim (fun t => h t.1) (fun t => k t.2))).symm
  rw [Finset.sum_congr rfl (fun a _ => row a),Finset.sum_comm]
  exact Finset.sum_congr rfl one

def direction (e f : E → V) (i : V) (ψ : X → ℝ) (a : E) : X → ℝ :=
  if f a = i then ψ else if e a = i then fun x => -ψ x else fun _ => 0

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] {ψ : X → ℝ}

omit [Fintype V] [Fintype E] in
theorem dir_bound (hψ : Bounded ψ) (i : V) (a : E) :
    Bounded (direction e f i ψ a) := by
  unfold direction
  split
  · exact hψ
  split
  · simpa only [neg_one_mul] using (Bounded.const (-1)).mul hψ
  exact Bounded.const 0

omit [Fintype V] [Fintype E] in
theorem project_reverse (r u v w : X) :
    tang (r-u) (v-w) = -tang (u-r) (w-v) := by
  rw [← neg_sub u r,← neg_sub w v,tang_apply,tang_apply,
    norm_neg,inner_neg_left,inner_neg_right,neg_neg,smul_neg]
  abel

variable [MeasurableSpace X] {μ : V → V → Measure X}
def pairing (μ : V → V → Measure X) (r w : V → X) (b : V → ℝ)
    (ψ : X → ℝ) (i j : V) : ℝ :=
  ∫ x, fderiv ℝ ψ x (tang (r j-r i) (w j-w i)) -
    (⟪w j-w i,x⟫ + b j - b i) * ψ x ∂μ i j

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem reverse (sym : ∀ i j, μ i j = μ j i)
    (r w : V → X) (b : V → ℝ) (hψ : ContDiff ℝ 1 ψ) (i j : V) :
    pairing μ r w b (fun x => -ψ x) j i = pairing μ r w b ψ i j := by
  unfold pairing
  rw [sym j i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [((hψ.differentiable one_ne_zero x).hasFDerivAt.fun_neg).fderiv,
    project_reverse,neg_apply,map_neg,neg_neg,
    ← neg_sub (w j) (w i),inner_neg_left]
  ring
#print axioms WinterStar.star_sum
#print axioms WinterStar.reverse

variable [BorelSpace X] [CompleteSpace X] [DecidableEq E]
  {J Y : Type} [MeasurableSpace Y]
  {ν : E → Measure X} {r w : V → X} {b : V → ℝ} {h : E → X → ℝ}

set_option maxHeartbeats 800000 in
theorem identity (L : Edges e f) (sym : ∀ i j, μ i j = μ j i)
    (meas : ∀ a, ν a = μ (e a) (f a))
    (I : Input J Y (WinterCenter.differences e f) ν (fun a => r (e a)-r (f a)) h)
    (hs : ∀ a, ∃ M, ∀ x, ‖fderiv ℝ (I.S a) x‖ ≤ M)
    (ha : ∀ a x, h a x = ⟪w (e a)-w (f a),x⟫ + (b (e a)-b (f a)))
    (hi : ∀ a, Integrable (fun x => h a x^2) (ν a))
    (center : ∀ c : V → ℝ, ∑ a, (∫ x, h a x ∂ν a) * (c (e a)-c (f a)) = 0)
    (eq : (∑ a, (ν a).real Set.univ *
      (‖w (e a)-w (f a)‖^2 - ⟪r (e a)-r (f a),w (e a)-w (f a)⟫^2 /
        ‖r (e a)-r (f a)‖^2)) = ∑ a, ∫ x, h a x^2 ∂ν a)
    (i : V) (hp : Bounded ψ) (vol : Volume I (direction e f i ψ)) :
    (∑ j ∈ Finset.univ.erase i, ∫ x, fderiv ℝ ψ x (tang (r j-r i) (w j-w i)) -
      (⟪w j-w i,x⟫ + b j - b i)*ψ x ∂μ i j) = 0 := by
  let k := direction e f i ψ
  let T := pairing μ r w b ψ i
  let U := fun a => pairing μ r w b (k a) (f a) (e a)
  have bd (a : E) : Bounded (k a) := dir_bound hp i a
  have oriented : (∑ a, U a) = ∑ j ∈ Finset.univ.erase i, T j := by
    refine star_sum L i T U ?_ ?_ ?_
    · intro a h'
      have hn : f a ≠ i := fun hz => L.distinct a (h'.trans hz.symm)
      simp only [U,T,k,direction,ite_eq_right hn,h',ite_true]
      exact reverse sym r w b hp.smooth i (f a)
    · intro a h'
      simp only [U,T,k,direction,h',ite_true]
    · intro a hn hf
      simp only [U,k,direction,ite_eq_right hn,ite_eq_right hf,pairing]
      apply integral_eq_zero_of_ae
      filter_upwards with x
      rw [(hasFDerivAt_const (0:ℝ) x).fderiv]
      simp
  change (∑ j ∈ Finset.univ.erase i, T j) = 0
  rw [← oriented]
  have H := WinterBounds.weak (D := WinterCenter.differences e f) I hs ha hi bd center eq vol
  rw [← sub_eq_zero,← Finset.sum_sub_distrib] at H
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) H
  let _ := (I.A a).fin
  have hx := cross_integrable (bd a).smooth ((bd a).ints (μ:=ν a)).2
    (tang (r (e a)-r (f a)) (w (e a)-w (f a)))
  have hy := mul_integrable (affine_c1 (ha a)).continuous (bd a).smooth.continuous
    (hi a) (bd a).ints.1
  rw [← integral_sub hx hy]
  unfold U pairing
  rw [sym (f a) (e a),← meas a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ha a x,add_sub_assoc]
#print axioms WinterStar.identity
end WinterStar
end
end

/- Source file Formal/Lean/WinterStarVolume.lean -/
section

/-! No extra surface integrability hypotheses are needed. The bounded
truncation argument uses only the regularised moment theorem. The
additional volume obligation can be discharged on the same cube cores
as the original estimate. -/
noncomputable section
open MeasureTheory Filter Topology WinterInterface WinterTangential WinterBounds
  WinterPolar WinterVolume
open scoped RealInnerProductSpace
namespace WinterStar
variable {X J Y E : Type} [MeasurableSpace X] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [BorelSpace X] [MeasurableSpace Y]
    {μ : Measure X}

omit [InnerProductSpace ℝ X] in
theorem surface_integrable (A : Chart J Y μ) {u : X → ℝ}
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (ad : Admissible A u) :
    Integrable u μ := by
  let _ := A.fin
  let g := fun x => min (u x) 1
  have hc : Continuous g := hu.min continuous_const
  have hg (x : X) : 0 ≤ g x := le_min (hn x) zero_le_one
  have ig : Integrable g μ := bounded_integrable hc ⟨1,fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hg x)]
    exact min_le_right _ _⟩
  have ag : Admissible A g := lower hc ad fun x => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hg x),abs_of_nonneg (hn x)]
    exact min_le_left _ _
  have bound : (∫ x, g x ∂μ) ≤ ∫ x, u x ∂μ :=
    le_of_tendsto_of_tendsto (moment A hc ag) (moment A hu ad)
      (Eventually.of_forall fun n => integral_mono (ag.1 n) (ad.1 n)
        (fun _ => min_le_left _ _))
  by_contra fail
  rw [integral_undef fail] at bound
  have hz := (integral_eq_zero_iff_of_nonneg hg ig).mp
    (le_antisymm bound (integral_nonneg hg))
  have eq : u =ᵐ[μ] 0 := by
    filter_upwards [hz] with x hx
    change min (u x) 1 = 0 at hx
    change u x = 0
    exact le_antisymm (by exact (min_le_iff.mp hx.le).resolve_right (by norm_num)) (hn x)
  exact fail ((integrable_congr eq).mpr (integrable_zero _ _ _))

variable [Fintype E] [DecidableEq E] {ν : E → Measure X}
    {r : E → X} {h k : E → X → ℝ} {C : Type} {d : C → E → ℝ}

omit [BorelSpace X] in
theorem test_c1 (I : Input J Y d ν r h) (hh : ∀ a, ContDiff ℝ 1 (h a)) (m : ℕ) (a : E) :
    ContDiff ℝ 1 (test I.S r I.z h m a) :=
  extend_C1 I.S _ I.smooth (proj_smooth r I.z) m (hh a)

theorem jump_integrable (I : Input J Y d ν r h)
    (hh : ∀ a, ContDiff ℝ 1 (h a)) (a : E) : Integrable (fun x => h a x^2) (ν a) := by
  have hf := surface_integrable (I.A a) ((test_c1 I hh 0 a).continuous.pow 2)
    (fun _ => sq_nonneg _) (I.square 0 a)
  refine hf.congr ?_
  filter_upwards [on_trace I 0 a] with x hx
  exact congrArg (fun t : ℝ => t^2) hx

variable [AddCommGroup C] [Module ℝ C] {D : C →ₗ[ℝ] E → ℝ}
    {U Ω : Type} [Fintype U] [MeasurableSpace Ω]

set_option maxHeartbeats 850000 in
/-- Supply core estimates for the perturbed fields. No extra chart,
envelope or regularity hypotheses on their extensions are required. -/
theorem volume_of_cubes (I : Input J Y D ν r h)
    (hs : ∀ a, ∃ M, ∀ x, ‖fderiv ℝ (I.S a) x‖ ≤ M)
    (hh : ∀ a, ContDiff ℝ 1 (h a)) (hk : ∀ a, Bounded (k a))
    (R : Exhaust X)
    (cubes : ∀ (t : ℝ) (m n l : ℕ), Core U Ω C
      (fun c => ∑ a, ∫ x in R.s l,
        (test I.S r I.z (fun a => perturb (h a) (k a) t) m a x + D c a)^2 ∂(I.A a).ν n)
      (∑ a, ∫ x in R.s l, energy
        (test I.S r I.z (fun a => perturb (h a) (k a) t) m a) x ∂(I.A a).ν n)) :
    Volume I k := by
  intro t m n
  let F := test I.S r I.z (fun a => perturb (h a) (k a) t) m
  have ad (a : E) :
      Admissible (I.A a) (fun x => F a x^2) ∧ Admissible (I.A a) (energy (F a)) := by
    unfold F test
    rw [extend_perturb]
    exact perturb_admissible (test_c1 I hh m a)
      (extension I.smooth hs r I.z m (hk a)) t (I.square m a) (I.grad m a)
  have hc (a : E) : ContDiff ℝ 1 (F a) :=
    extend_C1 I.S _ I.smooth (proj_smooth r I.z) m (perturb_c1 (hh a) (hk a).smooth t)
  exact exhaustion R D (fun a => (I.A a).ν n) F (fun a => energy (F a))
    (fun a => (I.A a).finite n)
    (fun a => (WinterCenter.linear_admissible (I.A a) (hc a).continuous (ad a).1).1 n)
    (fun a => (ad a).1.1 n) (fun a => (ad a).2.1 n)
    (fun l => cube (cubes t m n l))
#print axioms WinterStar.surface_integrable
#print axioms WinterStar.jump_integrable
#print axioms WinterStar.volume_of_cubes
end WinterStar
end
end

/- Source file Formal/Lean/WinterStationary.lean -/
section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterWinner
set_option maxHeartbeats 450000
variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {α : V → ℝ} {r : V → W} {b : V → ℝ}

omit [Nonempty V] [Fintype V] in
theorem hyperplane {v : W} (h : v ≠ 0) (c : ℝ) :
    ∀ᵐ x ∂stdGaussian W, ⟪v,x⟫ ≠ c := by
  let L : StrongDual ℝ W := innerSL ℝ v
  have hn : L ≠ 0 := by
    intro hh
    have e : ⟪v,v⟫ = 0 := congrArg (fun f : StrongDual ℝ W => f v) hh
    exact h (inner_self_eq_zero.mp e)
  have ht : (stdGaussian W).map L {c} = 0 := by
    rw [IsGaussian.map_eq_gaussianReal, variance_dual_stdGaussian]
    exact gaussianReal_absolutelyContinuous _ (Real.toNNReal_pos.mpr
      (sq_pos_of_pos (norm_pos_iff.mpr hn))).ne' (measure_singleton c)
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton c)] at ht
  rw [ae_iff]
  simp only [not_not];exact ht

theorem separated (hr : Function.Injective r) (b : V → ℝ) : unique r b := by
  have a : ∀ᵐ x ∂stdGaussian W, ∀ i j, i ≠ j →
      ⟪r i,x⟫+b i ≠ ⟪r j,x⟫+b j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    filter_upwards [hyperplane (sub_ne_zero.mpr (hr.ne h)) (b j - b i)] with x hw
    rw [inner_sub_left] at hw
    exact fun _ e => hw (by linarith)
  filter_upwards [a] with x hx
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ⟪r i,x⟫ + b i)
  refine ⟨i,hi.symm,fun j hj => Classical.byContradiction fun ne => hx j i ne ?_⟩
  exact Eq.trans (show ⟪r j,x⟫ + b j = top r b x from hj) hi

variable [DecidableEq V]
def bump (b : V → ℝ) (i : V) (t : ℝ) := fun j => b j + if j = i then t else 0

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem bound_shift (r : V → W) (b : V → ℝ) (i : V) (x : W) (s t : ℝ) :
    top r (bump b i s) x - top r (bump b i t) x ≤ |s-t| := by
  obtain ⟨j,hj,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j => ⟪r j,x⟫ + bump b i s j)
  unfold top
  rw [e]
  have h := Finset.le_sup' (fun j => ⟪r j,x⟫ + bump b i t j) hj
  apply le_trans (sub_le_sub_left h _)
  by_cases a : j = i
  · simp [bump,a];linarith [le_abs_self (s-t)]
  · simp [bump,a]

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem along_shift (i : V) (x : W) (hx : ∃! j, x ∈ domain r b j) :
    HasDerivAt (fun t => top r (bump b i t) x)
      ((domain r b i).indicator (fun _ => (1:ℝ)) x) 0 := by
  obtain ⟨j,hj,only⟩ := hx
  have hj' : ⟪r j,x⟫+b j = top r b x := hj
  let g (k : V) (t : ℝ) := ⟪r k,x⟫ + bump b i t k
  have c (k : V) : Continuous (g k) := by
    by_cases h : k=i <;> simp [g,bump,h] <;> fun_prop
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ k, g k t ≤ g j t := by
    refine eventually_all.mpr fun k => ?_
    by_cases e : k=j
    · exact Eventually.of_forall fun t => le_of_eq (congrArg (fun l => g l t) e)
    have h : ⟪r k,x⟫+b k < top r b x :=
      lt_of_le_of_ne (Finset.le_sup' (fun l => ⟪r l,x⟫+b l) (Finset.mem_univ _))
        (fun he => e (only k he))
    have z : g k 0 < g j 0 := by rw [← hj'] at h; simpa [g,bump] using h
    have hq : ∀ᶠ t in 𝓝 (0:ℝ), g k t < g j t := (isOpen_lt (c k) (c j)).mem_nhds z
    exact hq.mono (fun _ h => h.le)
  have same : (fun t => top r (bump b i t) x) =ᶠ[𝓝 0] g j := by
    filter_upwards [he] with t ht
    exact le_antisymm (Finset.sup'_le _ _ (fun k _ => ht k))
      (Finset.le_sup' (fun k => g k t) (Finset.mem_univ j))
  apply HasDerivAt.congr_of_eventuallyEq _ same
  by_cases eq : j=i
  · subst j
    rw [indicator_of_mem hj]
    simpa [g,bump] using (((hasDerivAt_id' (0:ℝ)).const_add (b i)).const_add ⟪r i,x⟫)
  · rw [indicator_of_notMem (fun h => eq (only i h).symm)]
    simpa [g,bump,eq] using hasDerivAt_const (0:ℝ) (⟪r j,x⟫+b j)


theorem coordinate (hr : Function.Injective r) (α b : V → ℝ) (i : V) :
    HasDerivAt (fun t => cost α r (bump b i t)) (mass r b i - α i) 0 := by
  let F : ℝ → W → ℝ := fun t => top r (bump b i t)
  let d := (domain r b i).indicator (fun _ => (1:ℝ))
  have slope : HasDerivAt (fun t => ∫ x, F t x ∂stdGaussian W)
      (∫ x, d x ∂stdGaussian W) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_lip (F:=F) (x₀:=0) (F':=d) (bound:=fun _ => (1:ℝ))
      (s:=Set.univ) univ_mem (Eventually.of_forall fun t => (cont r _).aestronglyMeasurable)
      (integrable _ _) ((integrable_const _).indicator (meas r b i)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_) (integrable_const _) ?_).2
    · apply LipschitzOnWith.of_dist_le_mul
      intro s _ t _
      simp only [Real.dist_eq,Real.coe_nnabs,abs_one,one_mul]
      exact abs_sub_le_iff.mpr ⟨bound_shift r b i x s t, by
        rw [abs_sub_comm s t];exact bound_shift r b i x t s⟩
    · exact (separated hr b).mono (fun x hx => along_shift i x hx)
  have w : (∫ x, d x ∂stdGaussian W) = mass r b i := by
    unfold d
    rw [integral_indicator (meas r b i),setIntegral_const]
    simp [mass]
  rw [w] at slope
  have e : (fun t => ∑ j, α j*bump b i t j) =
      fun t => (∑ j, α j*b j)+α i*t := by
    funext t
    simp [bump,mul_add,Finset.sum_add_distrib]
  unfold cost
  apply HasDerivAt.sub slope
  rw [e]
  simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (α i)).const_add (∑ j, α j*b j))

theorem masses (hr : Function.Injective r) (minim : ∀ c, cost α r b ≤ cost α r c) :
    mass r b = α := by
  funext i
  have loc : IsLocalMin (fun t => cost α r (bump b i t)) 0 := by
    have eq : bump b i 0 = b := by funext j;simp [bump]
    exact Eventually.of_forall (fun t => by simpa only [eq] using minim (bump b i t))
  exact sub_eq_zero.mp (loc.hasDerivAt_eq_zero (coordinate hr α b i))

#print axioms hyperplane
#print axioms separated
#print axioms coordinate
#print axioms masses
end WinterWinner
end
end

/- Source file Formal/Lean/WinterMinimum.lean -/
section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterWinner
set_option maxHeartbeats 450000
variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {α : V → ℝ} {r : V → W} {b : V → ℝ}

/-- Control even for colliding slopes. -/
theorem one_side (r q : V → W) (b c α : V → ℝ) :
    cost α r b - cost α q c ≤
    (∑ i, ‖r i - q i‖) * (∫ x, ‖x‖ ∂stdGaussian W) + (∑ i, |b i-c i|) -
      (∑ i, α i * b i) + ∑ i, α i * c i := by
  let m := ∑ i, ‖r i - q i‖
  let u := ∑ i, |b i-c i|
  have ix : Integrable (fun x : W => ‖x‖) (stdGaussian W) :=
    (IsGaussian.integrable_id (μ:=stdGaussian W)).norm
  have ig := (ix.const_mul m).add (integrable_const u)
  have bd : (∫ x, top r b x - top q c x ∂stdGaussian W) ≤
      ∫ x, m*‖x‖+u ∂stdGaussian W := by
    refine integral_mono ((integrable r b).sub (integrable q c)) ig ?_
    intro x
    obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ⟪r i,x⟫ + b i)
    change top r b x - top q c x ≤ m*‖x‖ + u
    unfold top
    rw [e]
    apply le_trans (sub_le_sub_left (Finset.le_sup' (fun i => ⟪q i,x⟫+c i) hi) _)
    have h : ‖r i - q i‖ ≤ m := Finset.single_le_sum (f:=fun i => ‖r i-q i‖)
      (fun _ _ => norm_nonneg _) hi
    have d : b i-c i ≤ u := (le_abs_self _).trans (Finset.single_le_sum
      (f:=fun i => |b i-c i|) (fun _ _ => abs_nonneg _) hi)
    have w := (real_inner_le_norm (r i-q i) x).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg x))
    rw [inner_sub_left] at w
    linarith
  rw [integral_sub (integrable r b) (integrable q c),integral_add (ix.const_mul m)
    (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul] at bd
  unfold cost
  dsimp [m,u] at bd
  linarith

theorem cost_cont (α : V → ℝ) (r : V → W) : Continuous (cost α r) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  let g (c : V → ℝ) := (∑ i, |c i-b i|) - (∑ i, α i * c i) + ∑ i, α i * b i
  let k (c : V → ℝ) := -(∑ i, |b i-c i|) + (∑ i, α i*b i) - ∑ i, α i*c i
  have u : Continuous g := by unfold g;fun_prop
  have v : Continuous k := by unfold k;fun_prop
  have a : Tendsto (fun c => cost α r b + g c) (𝓝 b) (𝓝 (cost α r b)) := by
    have z : g b = 0 := by simp [g]
    simpa [z] using (u.tendsto b).const_add (cost α r b)
  have d : Tendsto (fun c => cost α r b + k c) (𝓝 b) (𝓝 (cost α r b)) := by
    have z : k b = 0 := by simp [k]
    simpa [z] using (v.tendsto b).const_add (cost α r b)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le d a
  · intro c
    have h := one_side r r b c α
    simp only [sub_self,norm_zero,Finset.sum_const_zero,zero_mul,zero_add] at h
    dsimp [k]; linarith
  · intro c
    have h := one_side r r c b α
    simp only [sub_self,norm_zero,Finset.sum_const_zero,zero_mul,zero_add] at h
    dsimp [g];linarith

theorem minimum (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (r : V → W) :
    ∃ b, ∀ c, cost α r b ≤ cost α r c := by
  let R := cost α r 0
  let l := fun i => -R / α i
  have hR : 0 ≤ R := lower (fun i => (ha i).le) hs r _
  have orig : (0 : V → ℝ) ∈ Icc l 0 := ⟨fun i => div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hR) (ha i).le,le_rfl⟩
  obtain ⟨b,hb,minim⟩ := isCompact_Icc.exists_isMinOn ⟨_,orig⟩ (cost_cont α r).continuousOn
  refine ⟨b,fun c => ?_⟩
  by_cases z : R ≤ cost α r c
  · exact (minim orig).trans z
  let m := ∫ x, top r c x ∂stdGaussian W
  let d := fun i => c i - m
  have hi (i) : c i ≤ m := origin r c i
  have hd : d ∈ Icc l 0 := by
    refine ⟨fun i => ?_,fun i => sub_nonpos.mpr (hi i)⟩
    have y := Finset.single_le_sum (f:=fun j => α j * (m-c j))
      (s:=Finset.univ) (fun j _ => mul_nonneg (ha j).le (sub_nonneg.mpr (hi j))) (Finset.mem_univ i)
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hs,one_mul] at y
    apply (div_le_iff₀ (ha i)).mpr
    change ¬R ≤ m - ∑ j, α j*c j at z
    dsimp [d];linarith
  apply (minim hd).trans
  have e : top r d = fun x => top r c x - m := by
    funext x
    obtain ⟨i,hi',he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ⟪r i,x⟫+c i)
    unfold top
    apply le_antisymm
    · apply Finset.sup'_le
      intro j hj
      dsimp [d];rw [←add_sub_assoc]
      exact sub_le_sub (Finset.le_sup' (fun k => ⟪r k,x⟫+c k) hj) le_rfl
    · rw [he]
      have hh := Finset.le_sup' (fun j => ⟪r j,x⟫ + d j) hi'
      simpa only [d,add_sub_assoc] using hh
  unfold cost
  rw [e,integral_sub (integrable r c) (integrable_const _),integral_const,
    probReal_univ,one_smul]
  simp only [d,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hs,one_mul]
  linarith

#print axioms one_side
#print axioms cost_cont
#print axioms minimum
end WinterWinner
end
end

/- Source file Formal/Lean/WinterAttainment.lean -/
section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterWinner
set_option maxHeartbeats 450000
variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {α : V → ℝ} {r : V → W} {b : V → ℝ}

theorem compare (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (r q : V → W) :
    value α r - value α q ≤ (∑ i, ‖r i - q i‖) * (∫ x, ‖x‖ ∂stdGaussian W) := by
  obtain ⟨b,hb⟩ := minimum ha hs q
  have t := one_side r q b b α
  simp only [sub_self,abs_zero,Finset.sum_const_zero,add_zero,sub_add_cancel] at t
  exact (sub_le_sub (below (fun i => (ha i).le) hs r b)
    (show cost α q b ≤ value α q from le_ciInf hb)).trans t

theorem value_cont (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) :
    Continuous (value α : (V → W) → ℝ) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  let u := ∫ x, ‖x‖ ∂stdGaussian W
  let g := fun q : V → W => (∑ i, ‖q i - r i‖) * u
  have cg : Continuous g := by unfold g; fun_prop
  have zero : g r = 0 := by simp [g]
  have z : Tendsto g (𝓝 r) (𝓝 0) := zero ▸ cg.tendsto r
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun q => norm_nonneg _) _ z
  intro q
  rw [Real.norm_eq_abs]
  exact abs_sub_le_iff.mpr ⟨compare ha hs q r,by
    have d := compare ha hs r q
    simp_rw [norm_sub_rev (r _)] at d
    exact d⟩

theorem strict_point (hr : Function.Injective r) (i : V) (hp : 0 < mass r b i) :
    ∃ x : W, ∀ j, j ≠ i → ⟪r j,x⟫+b j < ⟪r i,x⟫+b i := by
  have h : ¬ ∀ᵐ x ∂stdGaussian W, x ∉ domain r b i := by
    intro hx
    rw [ae_iff] at hx
    simp only [not_not,ofPred_mem_eq] at hx
    simp [mass,Measure.real_def,hx] at hp
  by_contra hc
  apply h
  filter_upwards [separated hr b] with x hx
  intro hi
  obtain ⟨k,_,only⟩ := hx
  apply hc
  refine ⟨x,fun j ne => ?_⟩
  have e : ⟪r i,x⟫+b i = top r b x := hi
  rw [e]
  apply lt_of_le_of_ne (Finset.le_sup' (fun l => ⟪r l,x⟫+b l) (Finset.mem_univ _))
  exact fun eq => ne ((only j eq).trans (only i hi).symm)

theorem realize (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hr : Function.Injective r) :
    ∃ b, mass r b = α ∧ value α r = ∑ i, ⟪r i,moment r b i⟫ ∧
      ∀ i, ∃ x : W, ∀ j, j ≠ i → ⟪r j,x⟫+b j < ⟪r i,x⟫+b i := by
  classical
  obtain ⟨b,h⟩ := minimum ha hs r
  have e := masses hr h
  exact ⟨b,e,winner (separated hr b) e,fun i => strict_point hr i (by rw [e];exact ha i)⟩

#print axioms compare
#print axioms value_cont
#print axioms strict_point
#print axioms realize
end WinterWinner
end
end

/- Source file Formal/Lean/WinterVariation.lean -/
section

open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner
open scoped RealInnerProductSpace
noncomputable section
namespace WinterVariation
set_option maxHeartbeats 650000
variable {V W E : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {α : V → ℝ} {r : ℝ → V → W} {b : ℝ → V → ℝ}

def edge {U : Type} [Sub U] (e f : E → V) (x : V → U) (a : E) := x (e a) - x (f a)
def test (e f : E → V) (v : V → W) (u : V → ℝ) (a : E) (x : W) :=
  ⟪edge e f v a,x⟫ + edge e f u a
def obj (α : V → ℝ) (r : ℝ → V → W) (s : ℝ) := value α (r s)

def I := Ioo (0:ℝ) 1
/-- Each shift is an actual minimizer. No differentiability of the minimum
or its derivatives and no formula for the optimal masses are inputs. -/
structure Path (α : V → ℝ) (r : ℝ → V → W) (b : ℝ → V → ℝ) where
  pos : ∀ i, 0 < α i
  unit : ∑ i, α i = 1
  cont : ContinuousOn r (Icc 0 1)
  distinct : ∀ s ∈ I, Function.Injective (r s)
  best : ∀ s ∈ I, ∀ c, cost α (r s) (b s) ≤ cost α (r s) c
  vel : ℝ → V → W
  acc : ℝ → V → W
  dr : ∀ s ∈ I, ∀ i, HasDerivAt (fun t => r t i) (vel s i) s
  dv : ∀ s ∈ I, ∀ i, HasDerivAt (fun t => vel t i) (acc s i) s
  chord : ∀ s ∈ I, ∀ i j, ‖r s i - r s j‖^2 =
    (1-s) * ‖r 0 i-r 0 j‖^2 + s * ‖r 1 i-r 1 j‖^2

variable (p : Path α r b) {s : ℝ}
def d (r : ℝ → V → W) (t : ℝ) (i j : V) := ‖r t i - r t j‖^2
def rate (r : ℝ → V → W) (i j : V) := d r 1 i j - d r 0 i j
def M (r : ℝ → V → W) (b : ℝ → V → ℝ) (s : ℝ) := moment (r s) (b s)
def slope (p : Path α r b) (s : ℝ) := ∑ i, ⟪p.vel s i,M r b s i⟫
omit [BorelSpace W] in
include p in
theorem moving_chord (hs : s ∈ I) (i j : V) :
    2*⟪r s i-r s j,p.vel s i-p.vel s j⟫ = rate r i j := by
  have t := (p.dr s hs i).sub (p.dr s hs j)
  have f := t.inner ℝ t
  have h : HasDerivAt (fun t => (1-t) * d r 0 i j + t * d r 1 i j)
      (rate r i j) s := by
    unfold rate
    rw [sub_eq_neg_add (d r 1 i j)]
    have ht := ((((hasDerivAt_id' s).const_sub 1).mul_const (d r 0 i j)).add
      ((hasDerivAt_id' s).mul_const (d r 1 i j)))
    rw [neg_one_mul,one_mul] at ht
    exact ht
  have g : HasDerivAt (fun t => ⟪r t i-r t j,r t i-r t j⟫) (rate r i j) s := by
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [real_inner_self_eq_norm_sq,p.chord t ht];rfl
  have z := f.unique g
  simp only [Pi.sub_apply] at z
  rw [real_inner_comm (r s i-r s j)] at z
  linarith

omit [BorelSpace W] in
include p in
theorem acceleration (hs : s ∈ I) (i j : V) :
    ⟪p.acc s i-p.acc s j,r s i-r s j⟫ = -‖p.vel s i-p.vel s j‖^2 := by
  have f := ((p.dr s hs i).sub (p.dr s hs j)).inner ℝ
    ((p.dv s hs i).sub (p.dv s hs j))
  have g : HasDerivAt (fun t => ⟪r t i-r t j,p.vel t i-p.vel t j⟫) 0 s := by
    apply (hasDerivAt_const s (rate r i j/2)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    linarith [moving_chord p ht i j]
  have z := f.unique g
  simp only [Pi.sub_apply] at z
  rw [real_inner_self_eq_norm_sq,real_inner_comm] at z
  linarith

variable [Fintype E]
/-- The first variation of mass and first moment is expressed against
arbitrary affine tests. The cells and moments on the left use stdGaussian. -/
structure Sheet (p : Path α r b) (s : ℝ) (E : Type) [Fintype E] where
  e : E → V
  f : E → V
  μ : E → Measure W
  db : V → ℝ
  dm : V → W
  /-- Gauge invariant even if a common additive function is irregular. -/
  shift : ∀ i j, HasDerivAt (fun t => b t i - b t j) (db i - db j) s
  moment_deriv : ∀ i, HasDerivAt (fun t => M r b t i) (dm i) s
  tie : ∀ a, ∀ᵐ x ∂μ a, test e f (r s) (b s) a x = 0
  response : ∀ z c, (∑ i, ⟪z i,dm i⟫) =
    ∑ a, ∫ x, test e f z c a x * test e f (p.vel s) db a x ∂μ a
  flux : ∀ z : V → W, (∑ i, ⟪z i,M r b s i⟫) =
    ∑ a, (μ a).real univ * ⟪edge e f z a,edge e f (r s) a⟫
  neq : ∀ a, e a ≠ f a

variable {p} (q : Sheet p s E)
def h (q : Sheet p s E) := test q.e q.f (p.vel s) q.db
def jump (q : Sheet p s E) := ∑ a, ∫ x, (h q a x)^2 ∂q.μ a
def energy (q : Sheet p s E) :=
  ∑ a, (q.μ a).real univ * (‖edge q.e q.f (p.vel s) a‖^2 -
    ⟪edge q.e q.f (r s) a,edge q.e q.f (p.vel s) a⟫^2 / ‖edge q.e q.f (r s) a‖^2)
def coeff (q : Sheet p s E) (a : E) :=
  (q.μ a).real univ / (4*‖edge q.e q.f (r s) a‖^2)

omit [BorelSpace W] in
theorem center (q : Sheet p s E) (c : V → ℝ) :
    ∑ a, (∫ x, h q a x ∂q.μ a) * edge q.e q.f c a = 0 := by
  have eq := q.response (fun _ => 0) c
  simp only [test,edge,sub_self,inner_zero_left,zero_add,Finset.sum_const_zero,integral_const_mul] at eq
  simpa only [h,test,edge,mul_comm] using eq.symm

theorem first (q : Sheet p s E) (hs : s ∈ I) :
    HasDerivAt (obj α r) (slope p s) s := by
  classical
  have eq := q.response (r s) (b s)
  have z : (∑ i, ⟪r s i,q.dm i⟫) = 0 := by
    rw [eq]
    apply Finset.sum_eq_zero
    intro a _
    apply integral_eq_zero_of_ae
    filter_upwards [q.tie a] with x hx
    simp [hx]
  have d0 := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (p.dr s hs i).inner ℝ (q.moment_deriv i))
  rw [Finset.sum_add_distrib,z,zero_add] at d0
  apply d0.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact winner (separated (p.distinct t ht) (b t)) (masses (p.distinct t ht) (p.best t ht))

omit [BorelSpace W] in
theorem second (q : Sheet p s E) (hs : s ∈ I) :
    HasDerivAt (slope p) (jump q - energy q -
      ∑ a, coeff q a * (rate r (q.e a) (q.f a))^2) s := by
  have f := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (p.dv s hs i).inner ℝ (q.moment_deriv i))
  rw [Finset.sum_add_distrib,q.response _ q.db,q.flux] at f
  simp only [←sq] at f
  have eq : energy q + (∑ a, coeff q a * (rate r (q.e a) (q.f a))^2) =
      -(∑ a, (q.μ a).real univ * ⟪edge q.e q.f (p.acc s) a,edge q.e q.f (r s) a⟫) := by
    unfold energy
    rw [← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [coeff,edge,acceleration p hs,←moving_chord p hs]
    ring
  convert f using 1
  · rfl
  change _ = jump q + (∑ a, (q.μ a).real univ * ⟪edge q.e q.f (p.acc s) a,edge q.e q.f (r s) a⟫)
  linarith


omit [BorelSpace W] in
theorem coefficient_pos (q : Sheet p s E) (hs : s ∈ I) (a : E) (hw : 0 < (q.μ a).real univ) : 0 < coeff q a := by
  have n : edge q.e q.f (r s) a ≠ 0 :=
    sub_ne_zero.mpr ((p.distinct s hs).ne (q.neq a))
  exact div_pos hw (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr n)))

omit [BorelSpace W] in
theorem coefficient_nonneg (q : Sheet p s E) (a : E) : 0 ≤ coeff q a :=
  div_nonneg measureReal_nonneg (by positivity)

/-- Retain all pairs until the regularization has disappeared. -/
abbrev Live (q : Sheet p s E) := {a : E // 0 < (q.μ a).real univ}
def src (q : Sheet p s E) (a : Live q) := q.e a.val
def dst (q : Sheet p s E) (a : Live q) := q.f a.val

open Classical in
omit [BorelSpace W] in
theorem discard_zero (q : Sheet p s E) (g : E → ℝ) :
    (∑ a, coeff q a * g a) = ∑ a : Live q, coeff q a.val * g a.val := by
  let act := fun a => 0 < (q.μ a).real univ
  have t := Fintype.sum_subtype_add_sum_subtype act (fun a => coeff q a * g a)
  have z : (∑ a : {x // ¬ act x}, coeff q a.val * g a.val) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have he := le_antisymm (le_of_not_gt a.property) measureReal_nonneg
    simp [coeff,he]
  rw [z,add_zero] at t
  exact t.symm

#print axioms coefficient_nonneg
#print axioms discard_zero
#print axioms moving_chord
#print axioms acceleration
#print axioms center
#print axioms first
#print axioms second
#print axioms coefficient_pos
end WinterVariation
end
end

/- Source file Formal/Lean/WinterChain.lean -/
section

open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner
open scoped RealInnerProductSpace
noncomputable section
namespace WinterVariation
set_option maxHeartbeats 650000
variable {V W E : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {α : V → ℝ} {r : ℝ → V → W} {b : ℝ → V → ℝ}

/- Number of interfaces and actual measures may change at each parameter. -/
variable {Y : Type} [MeasurableSpace Y] {s : ℝ} {p : Path α r b}
structure Chart (p : Path α r b) (s : ℝ) (Y : Type) [MeasurableSpace Y] where
  n : ℕ
  z : Sheet p s (Fin n)
  data : WinterInterface.Input V Y (edge z.e z.f : (V → ℝ) → Fin n → ℝ)
    z.μ (edge z.e z.f (r s)) (h z)

theorem jump_bound (c : Chart p s Y) : jump c.z ≤ energy c.z :=
  WinterInterface.affine (edge c.z.e c.z.f) c.z.μ (edge c.z.e c.z.f (r s))
    (edge c.z.e c.z.f (p.vel s)) (h c.z) (edge c.z.e c.z.f c.z.db)
    (fun _ _ => rfl) (center c.z) c.data

def derivativeForm (L : W →ₗ[ℝ] W) : WinterFaces.Form W :=
  (innerₗ W).comp L + ((innerₗ W).comp L).flip

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem form_sym (L : W →ₗ[ℝ] W) (u v : W) :
    derivativeForm L u v = derivativeForm L v u :=
  add_comm (⟪L u,v⟫) (⟪L v,u⟫)

structure Junction (c : Chart p s Y) where
  lin : W →ₗ[ℝ] W
  moves : ∀ i j, lin (r s i - r s j) = p.vel s i - p.vel s j
  cover : WinterCells.Covered (r s) (b s) (src c.z) (dst c.z)
  tests : (∀ a, d r 1 (src c.z a) (dst c.z a) = d r 0 (src c.z a) (dst c.z a)) →
    WinterCells.CornerTest (derivativeForm lin) (r s) (b s) (energy c.z - jump c.z)

theorem real_deriv (all : ∀ t ∈ I, Nonempty (Chart p t Y)) (hs : s ∈ I) :
    deriv (obj α r) s = slope p s := by
  obtain ⟨c⟩ := all s hs
  exact (first c.z hs).deriv

theorem real_second (all : ∀ t ∈ I, Nonempty (Chart p t Y))
    (c : Chart p s Y) (hs : s ∈ I) :
    deriv (deriv (obj α r)) s = jump c.z - energy c.z -
       ∑ a, coeff c.z a * (rate r (c.z.e a) (c.z.f a))^2 := by
  apply HasDerivAt.deriv
  apply (second c.z hs).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact real_deriv all ht

theorem weak (all : ∀ t ∈ I, Nonempty (Chart p t Y)) :
    ConcaveOn ℝ (Icc 0 1) (obj α r) := by
  have ct : ContinuousOn (obj α r) (Icc 0 1) :=
    (value_cont p.pos p.unit).comp_continuousOn p.cont
  refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) ct ?_ ?_ ?_
  · rw [interior_Icc]
    intro t ht
    obtain ⟨c⟩ := all t ht
    exact (first c.z ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    obtain ⟨c⟩ := all t ht
    have e : deriv (obj α r) =ᶠ[𝓝 t] slope p := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact real_deriv all hu
    exact ((second c.z ht).congr_of_eventuallyEq e).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro t ht
  obtain ⟨c⟩ := all t ht
  change deriv (deriv (obj α r)) t ≤ 0
  rw [real_second all c ht]
  exact sub_nonpos.mpr ((sub_nonpos.mpr (jump_bound c)).trans
    (Finset.sum_nonneg fun a _ => mul_nonneg (coefficient_nonneg c.z a) (sq_nonneg _)))

theorem curvature (all : ∀ t ∈ I, Nonempty (Chart p t Y))
    (c : Chart p s Y) (j : Junction c) (hs : s ∈ I) (ne : d r 0 ≠ d r 1) :
    deriv (deriv (obj α r)) s < 0 := by
  classical
  have act (i) : ∃ x : W, ∀ k, i ≠ k → ⟪r s k,x⟫ + b s k < ⟪r s i,x⟫ + b s i := by
    have eq := masses (p.distinct s hs) (p.best s hs)
    obtain ⟨x,hx⟩ := strict_point (r:=r s) (b:=b s) (p.distinct s hs) i
      (by rw [eq]; exact p.pos i)
    exact ⟨x,fun k h => hx k h.symm⟩
  have vf (i k) : derivativeForm j.lin (r s i-r s k) (r s i-r s k) =
      d r 1 i k - d r 0 i k := by
    change ⟪j.lin _,_⟫ + ⟪j.lin _,_⟫ = _
    rw [j.moves,real_inner_comm,←two_mul]
    exact moving_chord p hs i k
  have der := real_second all c hs
  rw [discard_zero c.z (fun a => (rate r (c.z.e a) (c.z.f a))^2)] at der
  exact WinterStrict.strict (WinterCells.makeSlice (d₀:=d r 0) (d₁:=d r 1)
    (derivativeForm j.lin) (r s) (b s) (src c.z) (dst c.z) (fun a => coeff c.z a.val) (energy c.z)
    (jump c.z) (form_sym j.lin) vf act j.cover (fun a => coefficient_pos c.z hs a.val a.property) (jump_bound c)
    der j.tests) ne

/-- This conclusion names the optimized Gaussian integral, rather than a free function. -/
theorem strict_gaussian
    (C : ∀ t ∈ I, ∃ c : Chart p t Y, Nonempty (Junction c))
    (ne : d r 0 ≠ d r 1) :
    StrictConcaveOn ℝ (Icc 0 1) (fun u => value α (r u)) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1)
    ((value_cont p.pos p.unit).comp_continuousOn p.cont) ?_
  rw [interior_Icc]
  intro s hs
  obtain ⟨c,⟨j⟩⟩ := C s hs
  exact curvature (fun t ht => ⟨(C t ht).choose⟩) c j hs ne

#print axioms jump_bound
#print axioms form_sym
#print axioms real_deriv
#print axioms real_second
#print axioms weak
#print axioms curvature
#print axioms strict_gaussian
end WinterVariation
end
end
