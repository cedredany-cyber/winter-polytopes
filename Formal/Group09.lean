module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Lean.WinterUniversal
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/- Source file Formal/Lean/WinterWinner.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterWinner
set_option maxHeartbeats 1050000
variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- Actual Gaussian scores; no prescribed curve of optimized values. -/
def top (r : V → W) (b : V → ℝ) (x : W) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ⟪r i,x⟫ + b i)
def cost (α : V → ℝ) (r : V → W) (b : V → ℝ) :=
  (∫ x, top r b x ∂stdGaussian W) - ∑ i, α i * b i
def value (α : V → ℝ) (r : V → W) := ⨅ b, cost α r b
def domain (r : V → W) (b : V → ℝ) (i : V) :=
  {x | ⟪r i,x⟫ + b i = top r b x}
def mass (r : V → W) (b : V → ℝ) (i : V) :=
  (stdGaussian W).real (domain r b i)
def moment (r : V → W) (b : V → ℝ) (i : V) :=
  ∫ x in domain r b i, x ∂stdGaussian W
def unique (r : V → W) (b : V → ℝ) : Prop :=
  ∀ᵐ x ∂stdGaussian W, ∃! i, x ∈ domain r b i
variable {α : V → ℝ} {r : V → W} {b : V → ℝ}
omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem cont (r : V → W) (b : V → ℝ) : Continuous (top r b) := by
  let g : V → W → ℝ := fun i x => ⟪r i,x⟫ + b i
  have t := Continuous.finset_sup' (f:=g) Finset.univ_nonempty
    (fun i _ => (continuous_const.inner continuous_id).add continuous_const)
  simpa only [show top r b = Finset.univ.sup' Finset.univ_nonempty g by
    funext x; rw [Finset.sup'_apply];rfl] using t

omit [FiniteDimensional ℝ W] in
theorem meas (r : V → W) (b : V → ℝ) (i : V) : MeasurableSet (domain r b i) :=
  (isClosed_eq (show Continuous (fun x : W => ⟪r i,x⟫ + b i) from
    (continuous_const.inner continuous_id).add continuous_const) (cont r b)).measurableSet

theorem affine (v : W) (c : ℝ) :
    Integrable (fun x => ⟪v,x⟫ + c) (stdGaussian W) :=
  (Integrable.const_inner v IsGaussian.integrable_id).add (integrable_const c)

theorem integrable (r : V → W) (b : V → ℝ) : Integrable (top r b) (stdGaussian W) := by
  have q : Integrable (fun x => ∑ i, ‖⟪r i,x⟫ + b i‖) (stdGaussian W) :=
    integrable_finsetSum _ (fun i _ => (affine (r i) (b i)).norm)
  apply q.mono' (cont r b).aestronglyMeasurable
  filter_upwards with x
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ⟪r i,x⟫ + b i)
  unfold top
  rw [e]
  exact Finset.single_le_sum (f:=fun i => ‖⟪r i,x⟫ + b i‖) (fun _ _ => norm_nonneg _) hi

omit [Nonempty V] [Fintype V] [FiniteDimensional ℝ W] [BorelSpace W] in
theorem integrate {μ : Measure W} [IsFiniteMeasure μ] [CompleteSpace W] 
    (a : Integrable (fun x : W => x) μ) (v : W) (d : ℝ) :
    (∫ x, ⟪v,x⟫ + d ∂μ) = ⟪v,(∫ x, x ∂μ)⟫ + ∫ _ : W, d ∂μ := by
  have t : Integrable (fun x => ⟪v,x⟫) μ := Integrable.const_inner (𝕜:=ℝ) v a
  exact (integral_add t (integrable_const d)).trans 
    (congrArg (fun z => z + ∫ _ : W, d ∂μ) (integral_inner (𝕜:=ℝ) a v))

theorem origin (r : V → W) (b : V → ℝ) (i : V) :
    b i ≤ ∫ x, top r b x ∂stdGaussian W := by
  have a : Integrable (id : W → W) (stdGaussian W) := IsGaussian.integrable_id
  have h := integral_mono (affine (r i) (b i)) (integrable r b)
    (fun x => Finset.le_sup' (fun j => ⟪r j,x⟫ + b j) (Finset.mem_univ i))
  rw [integrate a,integral_const] at h
  simpa [id,integral_id_stdGaussian] using h

theorem lower (ha : ∀ i, 0 ≤ α i) (hs : ∑ i, α i = 1) (r : V → W) (b : V → ℝ) :
    0 ≤ cost α r b := by
  unfold cost
  apply sub_nonneg.mpr
  simpa [← Finset.sum_mul,hs] using Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (origin r b i) (ha i))

theorem below (ha : ∀ i, 0 ≤ α i) (hs : ∑ i, α i = 1) (r : V → W) (b : V → ℝ) :
    value α r ≤ cost α r b := by
  apply ciInf_le _ b
  exact ⟨0,forall_mem_range.mpr (lower ha hs r)⟩

theorem against (h : unique r b) (c : V → ℝ) (hm : mass r b = α) :
    (∑ i, ⟪r i,moment r b i⟫) ≤ cost α r c ∧
    (c = b → (∑ i, ⟪r i,moment r b i⟫) = cost α r c) := by
  let g (i : V) (x : W) := (domain r b i).indicator (fun z => ⟪r i,z⟫ + c i) x
  have ig (i : V) : Integrable (g i) (stdGaussian W) :=
    (affine _ _).indicator (meas r b i)
  have f : (∫ x, ∑ i, g i x ∂stdGaussian W) =
      (∑ i, ⟪r i,moment r b i⟫) + ∑ i, α i * c i := by
    rw [integral_finsetSum _ (fun i _ => ig i),←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have a : IntegrableOn (id : W → W) (domain r b i) (stdGaussian W) :=
      IsGaussian.integrable_id.integrableOn
    unfold g
    rw [integral_indicator (meas r b i),
      integrate a,setIntegral_const,←hm]
    rfl
  have point : ∀ᵐ x ∂stdGaussian W, (∑ i, g i x) ≤ top r c x ∧
      (c = b → (∑ i, g i x) = top r c x) := by
    filter_upwards [h] with x hx
    obtain ⟨i,hi,hx⟩ := hx
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj => indicator_of_notMem (fun hj' => hj (hx j hj')) _)]
    rw [indicator_of_mem hi]
    refine ⟨Finset.le_sup' (fun j => ⟪r j,x⟫+c j) (Finset.mem_univ i),?_⟩
    rintro rfl
    exact hi
  unfold cost
  constructor
  · rw [le_sub_iff_add_le,←f]
    exact integral_mono_ae (integrable_finsetSum _ (fun i _ => ig i)) (integrable r c)
      (point.mono fun _ hx => hx.1)
  · intro eq
    rw [eq_sub_iff_add_eq,←f]
    exact integral_congr_ae (point.mono fun _ hx => hx.2 eq)

theorem winner (h : unique r b) (hm : mass r b = α) :
    value α r = ∑ i, ⟪r i,moment r b i⟫ := by
  exact le_antisymm (ciInf_le_of_le
    ⟨_,forall_mem_range.mpr fun c => (against h c hm).1⟩ b (against h b hm |>.2 rfl).ge)
    (le_ciInf fun c => (against h c hm).1)

#print axioms integrable
#print axioms lower
#print axioms against
#print axioms winner
end WinterWinner
end
end

/- Source file Formal/Lean/WinterProductLaw.lean -/
section

open MeasureTheory ProbabilityTheory Set WithLp
open scoped RealInnerProductSpace
noncomputable section
namespace WinterWinner

/-- Independence of the two orthogonal factors of a standard Gaussian. -/
theorem stdGaussian_pair (E F : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] :
    (stdGaussian (WithLp 2 (E × F))).map (fun x => WithLp.ofLp x) =
      (stdGaussian E).prod (stdGaussian F) := by
  apply charFun_eq_prod_iff.mp
  intro t
  have hto : Measurable (toLp 2 : E × F → WithLp 2 (E × F)) :=
    (MeasurableEquiv.toLp 2 (E × F)).measurable
  have hof : Measurable (fun x : WithLp 2 (E × F) => ofLp x) :=
    (MeasurableEquiv.toLp 2 (E × F)).symm.measurable
  rw [Measure.map_map hto hof]
  have hid : (toLp 2 : E × F → WithLp 2 (E × F)) ∘ (fun x => ofLp x) = id := rfl
  rw [hid, Measure.map_id, charFun_stdGaussian, charFun_stdGaussian,
    charFun_stdGaussian, ← Complex.exp_add]
  simp only [← Complex.ofReal_pow, prod_norm_sq_eq_of_L2, Complex.ofReal_add]
  rw [neg_add, add_div]
  rfl

variable {V U E F : Type} [Fintype V] [Nonempty V] [Fintype U] [Nonempty U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem domain_iff_scores (r : V → E) (b : V → ℝ) (i : V) (x : E) :
    x ∈ domain r b i ↔ ∀ k, ⟪r k,x⟫ + b k ≤ ⟪r i,x⟫ + b i := by
  change ⟪r i,x⟫ + b i = top r b x ↔ _
  constructor
  · intro h k
    rw [h]
    exact Finset.le_sup' (fun j => ⟪r j,x⟫ + b j) (Finset.mem_univ k)
  · intro h
    exact le_antisymm (Finset.le_sup' (fun j => ⟪r j,x⟫ + b j) (Finset.mem_univ i))
      (Finset.sup'_le _ _ (fun j _ => h j))

/-- With additive offsets, each winning cell is a Cartesian product.
This includes ties, so neither family needs distinct sites. -/
theorem mass_pair (r : V → E) (q : U → F) (b : V → ℝ) (c : U → ℝ) (i : V) (j : U) :
    mass (fun ij : V × U => WithLp.toLp 2 (r ij.1, q ij.2))
      (fun ij => b ij.1 + c ij.2) (i,j) = mass r b i * mass q c j := by
  have he : domain (fun ij : V × U => toLp 2 (r ij.1, q ij.2))
      (fun ij => b ij.1 + c ij.2) (i,j) =
      (fun x => ofLp x) ⁻¹' (domain r b i ×ˢ domain q c j) := by
    ext x
    rw [domain_iff_scores, Set.mem_preimage, Set.mem_prod, domain_iff_scores, domain_iff_scores]
    simp only [prod_inner_apply]
    constructor
    · intro h
      constructor
      · intro k
        have hk := h (k,j)
        dsimp only at hk
        linarith
      · intro k
        have hk := h (i,k)
        dsimp only at hk
        linarith
    · rintro ⟨hl,hr⟩ ⟨k,l⟩
      dsimp only
      linarith [hl k, hr l]
  unfold mass Measure.real
  have hof : Measurable (fun x : WithLp 2 (E × F) => ofLp x) :=
    (MeasurableEquiv.toLp 2 (E × F)).symm.measurable
  rw [he, ← Measure.map_apply hof
    ((meas r b i).prod (meas q c j)), stdGaussian_pair, Measure.prod_prod, ENNReal.toReal_mul]

#print axioms stdGaussian_pair
#print axioms mass_pair
end WinterWinner
end
end

/- Source file Formal/Lean/WinterThreshold.lean -/
section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators Interval
noncomputable section

namespace Winter.Fibres

/-- A half-line. At an endpoint, ties are assigned to the upper cut. -/
def gate (u : Bool) (a q : ℝ) : ℝ :=
  if u then (if q ≤ a then 1 else 0) else (if q ≤ a then 0 else 1)

def orient (u : Bool) : ℝ := if u then 1 else -1

theorem gate_small (u : Bool) (a q : ℝ) : ‖gate u a q‖ ≤ 1 := by
  cases u <;> by_cases h : q ≤ a <;> simp [gate, h]

theorem gate_meas (u : Bool) (a : ℝ) : Measurable (gate u a) := by
  cases u
  · change Measurable (fun q => if q ≤ a then (0:ℝ) else 1)
    exact Measurable.ite (measurableSet_Iic (a:=a)) (measurable_const (a:=(0 : ℝ))) (measurable_const (a:=(1:ℝ)))
  · change Measurable (fun q => if q ≤ a then (1:ℝ) else 0)
    exact Measurable.ite (measurableSet_Iic (a:=a)) (measurable_const (a:=(1 : ℝ))) (measurable_const (a:=(0:ℝ)))

theorem jump {F : ℝ → ℝ} (h : Integrable F) (u : Bool) (a b : ℝ) :
    (∫ q, F q * (gate u b q - gate u a q)) = orient u * ∫ q in a..b, F q := by
  have he : (fun q => F q * (gate u b q - gate u a q)) =
      fun q => orient u * ((Iic b).indicator F q - (Iic a).indicator F q) := by
    funext q
    cases u <;> by_cases ha : q ≤ a <;> by_cases hb : q ≤ b <;>
      simp [gate, orient, indicator, ha, hb]
  rw [he, integral_const_mul, integral_sub (h.indicator measurableSet_Iic)
    (h.indicator measurableSet_Iic), integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Iic,
    intervalIntegral.integral_Iic_sub_Iic h.integrableOn h.integrableOn]

theorem stable {r z : ℝ → ℝ} {s : ℝ} (hr : ContinuousAt r s) (hz : ContinuousAt z s)
    (ne : r s ≠ z s) (u : Bool) :
    ∀ᶠ h in 𝓝 s, ∀ q ∈ uIcc (r s) (r h), gate u (z h) q = gate u (z s) (r s) := by
  rcases ne.lt_or_gt with lt|gt
  · filter_upwards [hr.eventually_lt hz lt,
      (continuousAt_const (y := r s)).eventually_lt hz lt] with h ht hs
    intro q hq
    have hq' := (ordConnected_Iio.uIcc_subset hs ht) hq
    simp [gate, (show q < z h from hq').le, lt.le]
  · filter_upwards [hz.eventually_lt hr gt,
      hz.eventually_lt (continuousAt_const (y := r s)) gt] with h ht hs
    intro q hq
    have hq' := (ordConnected_Ioi.uIcc_subset hs ht) hq
    simp [gate, not_le.mpr (show z h < q from hq'), not_le.mpr gt]

theorem sweep {r F : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {s d : ℝ} (u : Bool)
    (hr : HasDerivAt r d s) (hc : Continuous F)
    (hi : ∀ t, Integrable (fun q => F q * K t q))
    (hk : ∀ᶠ t in 𝓝 s, ∀ q ∈ uIcc (r s) (r t), K t q = K s (r s)) :
    HasDerivAt (fun t => ∫ q, F q * K t q * (gate u (r t) q - gate u (r s) q))
      (orient u * (F (r s) * K s (r s) * d)) s := by
  have hc' : Continuous (fun q => F q * K s (r s)) := hc.mul continuous_const
  have hf := intervalIntegral.integral_hasDerivAt_right
    (hc'.intervalIntegrable (r s) (r s)) (hc'.stronglyMeasurableAtFilter _ _) hc'.continuousAt
  apply ((hf.comp s hr).const_mul (orient u)).congr_of_eventuallyEq
  filter_upwards [hk] with t ht
  rw [jump (hi t)]
  exact congrArg (fun x => orient u * x)
    (intervalIntegral.integral_congr (fun q hq => congrArg (F q * ·) (ht q hq)))

theorem sweep_bound {F K : ℝ → ℝ} {C : ℝ} (u : Bool) (a b : ℝ)
    (hi : Integrable (fun q => F q * K q))
    (hf : ∀ q, ‖F q‖ ≤ C) (hk : ∀ q, ‖K q‖ ≤ 1) :
    |∫ q, F q * K q * (gate u b q - gate u a q)| ≤ C * |b - a| := by
  have hu : |orient u| = 1 := by cases u <;> simp [orient]
  rw [jump hi, abs_mul, hu, one_mul, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro q _
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hk q)
    (norm_nonneg _)).trans (by simpa using hf q))

#print axioms sweep
#print axioms sweep_bound
end Winter.Fibres
end
end

/- Source file Formal/Lean/WinterCell.lean -/
section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators Interval
noncomputable section
namespace Winter.Fibres

variable {J : Type*} [DecidableEq J]

/-- Every mixed product uses a single moving endpoint and all other cuts frozen
    at either the old or the new parameter, according to a fixed order. -/
theorem telescope (S : Finset J) :
    ∃ m : J → J → Bool, ∀ u v : J → ℝ, (∏ j ∈ S, u j) - ∏ j ∈ S, v j =
      ∑ j ∈ S, (∏ k ∈ S.erase j, if m j k then u k else v k) * (u j - v j) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ => true, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨fun j k => if j = a then true else if k = a then false else m j k, ?_⟩
    intro u v
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    simp only [↓reduceIte]
    have hrest : (∑ j ∈ S, (∏ k ∈ (insert a S).erase j,
          if (if j = a then true else if k = a then false else m j k) then u k else v k)
          * (u j - v j)) =
        v a * ((∏ j ∈ S, u j) - ∏ j ∈ S, v j) := by
      rw [hm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have ne : j ≠ a := fun e => ha (e ▸ hj)
      rw [Finset.erase_insert_of_ne ne.symm,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      simp only [ite_eq_right ne, ↓reduceIte, Bool.false_eq_true, mul_assoc]
      congr 2
      apply Finset.prod_congr rfl
      intro k hk
      have nk : k ≠ a := fun e => ha (e ▸ Finset.mem_of_mem_erase hk)
      simp [nk]
    rw [hrest]
    ring

variable (S : Finset J) (u : J → Bool)

omit [DecidableEq J] in
def cuts (a : J → ℝ) (q : ℝ) : ℝ := ∏ j ∈ S, gate (u j) (a j) q

omit [DecidableEq J] in
theorem cuts_small (a : J → ℝ) (q : ℝ) : ‖cuts S u a q‖ ≤ 1 := by
  unfold cuts
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => gate_small _ _ _)

omit [DecidableEq J] in
theorem cuts_meas (a : J → ℝ) : Measurable (cuts S u a) := by
  exact Finset.measurable_prod S (fun j _ => gate_meas (u j) (a j))

omit [DecidableEq J] in
theorem cut_int (a : J → ℝ) {F : ℝ → ℝ} (hi : Integrable F) :
    Integrable (fun q => F q * cuts S u a q) :=
  hi.mul_bdd (cuts_meas S u a).aestronglyMeasurable (ae_of_all _ (cuts_small S u a))

def mixed (m : J → J → Bool) (a b : J → ℝ) (j : J) :=
  cuts (S.erase j) u (fun k => if m j k then b k else a k)

def slice (F : ℝ → ℝ) (a : J → ℝ) := ∫ q, F q * cuts S u a q

theorem slice_shift (F : ℝ → ℝ) (hi : Integrable F) :
    ∃ m : J → J → Bool, ∀ a b : J → ℝ,
      slice S u F b - slice S u F a =
      ∑ j ∈ S, ∫ q, F q * mixed S u m a b j q * (gate (u j) (b j) q - gate (u j) (a j) q) := by
  obtain ⟨m, hm⟩ := telescope S
  refine ⟨m, ?_⟩
  intro a b
  unfold slice
  rw [← integral_sub (cut_int S u b hi) (cut_int S u a hi), ← integral_finsetSum]
  · congr 1
    funext q
    rw [← mul_sub]
    unfold cuts
    rw [hm (fun j => gate (u j) (b j) q) (fun j => gate (u j) (a j) q), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc]
    unfold mixed cuts
    congr 2
    apply Finset.prod_congr rfl
    intro k _
    cases h : m j k <;> simp [h]
  · intro j _
    have hk : Integrable (fun q => F q * mixed S u m a b j q) := cut_int _ _ _ hi
    apply hk.mul_bdd (((gate_meas _ _).sub (gate_meas _ _)).aestronglyMeasurable)
      (c := 1 + 1)
    exact ae_of_all _ fun q => (norm_sub_le _ _).trans
      (add_le_add (gate_small _ _ _) (gate_small _ _ _))
#print axioms slice_shift


def flux (F : ℝ → ℝ) (a d : J → ℝ) : ℝ :=
  ∑ j ∈ S, orient (u j) * (F (a j) * cuts (S.erase j) u a (a j) * d j)

theorem slice_deriv {F : ℝ → ℝ} (hi : Integrable F) (hc : Continuous F)
    {r : ℝ → J → ℝ} {d : J → ℝ} {s : ℝ}
    (hr : ∀ j ∈ S, HasDerivAt (fun t => r t j) (d j) s)
    (hne : Set.InjOn (r s) ↑S) :
    HasDerivAt (fun t => slice S u F (r t)) (flux S u F (r s) d) s := by
  obtain ⟨m, hm⟩ := slice_shift S u F hi
  let A (j : J) (t : ℝ) :=
    ∫ q, F q * mixed S u m (r s) (r t) j q * (gate (u j) (r t j) q - gate (u j) (r s j) q)
  have he : (fun t => slice S u F (r t)) = fun t => (∑ j ∈ S, A j t) + slice S u F (r s) := by
    funext t
    exact (sub_eq_iff_eq_add.mp (hm (r s) (r t)))
  rw [he]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro j hj
  let z (k : J) (t : ℝ) := if m j k then r t k else r s k
  have zs (k : J) : z k s = r s k := by simp [z]
  have zc (k : J) (hk : k ∈ S) : ContinuousAt (z k) s := by
    unfold z
    cases m j k
    · exact continuousAt_const
    · exact (hr k hk).continuousAt
  have st : ∀ᶠ t in 𝓝 s, ∀ k ∈ S.erase j, ∀ q ∈ uIcc (r s j) (r t j),
      gate (u k) (z k t) q = gate (u k) (z k s) (r s j) := by
    apply (S.erase j).eventually_all.mpr
    intro k hk
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hk
    exact stable (hr j hj).continuousAt (zc k mem)
      (by rw [zs]; exact fun e => ne (hne mem hj e.symm)) (u k)
  let K (t : ℝ) := mixed S u m (r s) (r t) j
  have sk : ∀ᶠ t in 𝓝 s, ∀ q ∈ uIcc (r s j) (r t j), K t q = K s (r s j) := by
    filter_upwards [st] with t ht
    intro q hq
    exact Finset.prod_congr rfl fun k hk => ht k hk q hq
  have k0 : K s = cuts (S.erase j) u (r s) := by simp [K, mixed]
  have H := sweep (u j) (hr j hj) hc (K := K) (fun _ => cut_int _ _ _ hi) sk
  rw [k0] at H
  exact H

theorem slice_bound {F : ℝ → ℝ} (hi : Integrable F) {C : ℝ} (hf : ∀ q, ‖F q‖ ≤ C)
    (a b : J → ℝ) :
    |slice S u F b - slice S u F a| ≤ C * ∑ j ∈ S, |b j - a j| := by
  obtain ⟨m, hm⟩ := slice_shift S u F hi
  rw [hm, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  exact sweep_bound (K := mixed S u m a b j) _ _ _ (cut_int _ _ _ hi) hf (cuts_small _ _ _)

#print axioms slice_deriv
#print axioms slice_bound
end Winter.Fibres
end
end

/- Source file Formal/Lean/WinterNormal.lean -/
section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators Interval
noncomputable section
namespace Winter.Fibres


def weighted (a b q : ℝ) : ℝ := gaussianPDFReal 0 1 q * (a + b * q)

def envelope (a b : ℝ) : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (|a| + |b|)

theorem weighted_cts (a b : ℝ) : Continuous (weighted a b) := by
  unfold weighted gaussianPDFReal
  fun_prop

theorem normal_affine_int (a b : ℝ) :
    Integrable (fun q => a + b * q) (gaussianReal 0 1) := by
  have h : Integrable id (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  exact (integrable_const a).add (h.const_mul b)

theorem weighted_int (a b : ℝ) : Integrable (weighted a b) := by
  have h := normal_affine_int a b
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  simp only [toReal_gaussianPDF, smul_eq_mul] at h
  exact h

theorem weighted_le (a b q : ℝ) : ‖weighted a b q‖ ≤ envelope a b := by
  have e : 1 ≤ Real.exp (q^2/2) := Real.one_le_exp_iff.mpr (by positivity)
  have f : |q| ≤ Real.exp (q^2/2) := by
    nlinarith [Real.add_one_le_exp (q^2/2), sq_nonneg (|q|-1), sq_abs q]
  have u : |a + b*q| ≤ (|a|+|b|)*Real.exp (q^2/2) := by
    apply (abs_add_le _ _).trans
    rw [add_mul, abs_mul]
    exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) e)
      (mul_le_mul_of_nonneg_left f (abs_nonneg _))
  rw [weighted, envelope, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 q)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div, Real.exp_neg]
  rw [mul_assoc, ← div_eq_inv_mul _ (Real.exp (q^2/2))]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (Real.exp_pos _)).mpr u) (by positivity)

theorem envelope_nonneg (a b : ℝ) : 0 ≤ envelope a b := by
  exact (norm_nonneg _).trans (weighted_le a b 0)

variable {J : Type*} (S : Finset J) (u : J → Bool)

/-- Conditional Gaussian mass (a=1,b=0), longitudinal moment (a=0,b=1),
or a transverse coordinate (a=yᵢ,b=0). -/
def normalSlice (a b : ℝ) (r : J → ℝ) : ℝ :=
  ∫ q, (a + b * q) * cuts S u r q ∂gaussianReal 0 1

theorem via_density (a b : ℝ) (r : J → ℝ) :
    normalSlice S u a b r = slice S u (weighted a b) r := by
  unfold normalSlice slice weighted
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, mul_assoc]

theorem normal_change (a b : ℝ) (r z : J → ℝ) :
    |normalSlice S u a b z - normalSlice S u a b r| ≤ envelope a b * ∑ j ∈ S, |z j - r j| := by
  classical
  rw [via_density, via_density]
  exact slice_bound S u (weighted_int a b) (weighted_le a b) r z

theorem normal_deriv [DecidableEq J] (a b : ℝ)
    {r : ℝ → J → ℝ} {d : J → ℝ} {s : ℝ}
    (hr : ∀ j ∈ S, HasDerivAt (fun t => r t j) (d j) s)
    (hne : Set.InjOn (r s) ↑S) :
    HasDerivAt (fun t => normalSlice S u a b (r t))
      (flux S u (weighted a b) (r s) d) s := by
  simp_rw [via_density]
  exact slice_deriv S u (weighted_int a b) (weighted_cts a b) hr hne

#print axioms weighted_le
#print axioms normal_change
#print axioms normal_deriv

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem integrate_deriv {M : ℝ → Y → ℝ} {D B : Y → ℝ} {s : ℝ}
    (hi : ∀ᶠ t in 𝓝 s, Integrable (M t) ν)
    (hd : ∀ᵐ y ∂ν, HasDerivAt (fun t => M t y) (D y) s)
    (hB : Integrable B ν)
    (hb : ∀ᶠ t in 𝓝 s, ∀ᵐ y ∂ν, |M t y - M s y| ≤ B y * |t - s|) :
    HasDerivAt (fun t => ∫ y, M t y ∂ν) (∫ y, D y ∂ν) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  let F (t : ℝ) (y : Y) := slope (fun h => M h y) s t
  have his := hi.self_of_nhds
  have him : ∀ᶠ t in 𝓝[≠] s, Integrable (M t) ν := hi.filter_mono nhdsWithin_le_nhds
  have hm : ∀ᶠ t in 𝓝[≠] s, AEStronglyMeasurable (F t) ν := by
    filter_upwards [him] with t ht
    simp only [F, slope_def_field]
    exact ((ht.sub his).div_const _).aestronglyMeasurable
  have hbound : ∀ᶠ t in 𝓝[≠] s, ∀ᵐ y ∂ν, ‖F t y‖ ≤ B y := by
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hn
    filter_upwards [ht] with y hy
    simp only [F, slope_def_field, Real.norm_eq_abs, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (show t ≠ s from hn)))).mpr hy
  have hl : ∀ᵐ y ∂ν, Tendsto (fun t => F t y) (𝓝[≠] s) (𝓝 (D y)) :=
    hd.mono fun _ hy => hasDerivAt_iff_tendsto_slope.mp hy
  apply (tendsto_integral_filter_of_dominated_convergence B hm hbound hB hl).congr'
  filter_upwards [him] with t ht
  simp only [F, slope_def_field, integral_div, integral_sub ht his]

#print axioms integrate_deriv
end Winter.Fibres
end
end

/- Source file Formal/Lean/WinterProduct.lean -/
section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators Interval
noncomputable section
namespace Winter.Fibres


variable {J Y : Type*} [MeasurableSpace Y]
variable (S : Finset J) (u : J → Bool)

def payload (A B : Y → ℝ) (r : Y → J → ℝ) (z : Y × ℝ) : ℝ :=
  (A z.1 + B z.1 * z.2) * cuts S u (r z.1) z.2

theorem prod_int {ν : Measure Y} {A B : Y → ℝ} (ha : Integrable A ν) (hb : Integrable B ν)
    {r : Y → J → ℝ} (hr : ∀ j ∈ S, Measurable (fun y => r y j)) :
    Integrable (payload S u A B r) (ν.prod (gaussianReal 0 1)) := by
  have hg : Integrable id (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hh : Measurable (fun z : Y × ℝ => cuts S u (r z.1) z.2) := by
    unfold cuts
    refine Finset.measurable_prod S ?_
    intro j hj
    have ms : MeasurableSet {z : Y × ℝ | z.2 ≤ r z.1 j} :=
      measurableSet_le measurable_snd ((hr j hj).comp measurable_fst)
    unfold gate
    cases u j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact Measurable.ite ms measurable_const measurable_const
  exact ((ha.comp_fst _).add (hb.mul_prod hg)).mul_bdd hh.aestronglyMeasurable
    (c := 1) (ae_of_all _ fun z => cuts_small S u (r z.1) z.2)

variable [DecidableEq J]

/-- Disintegrate over the last coordinate. A bound on the displacements of the
endpoints suffices, without any bound on the inverse spacing between cuts. -/
theorem prod_deriv {ν : Measure Y} [SFinite ν] {A B W : Y → ℝ}
    (ha : Integrable A ν) (hb : Integrable B ν)
    {r : ℝ → Y → J → ℝ} {d : Y → J → ℝ} {s : ℝ}
    (hr : ∀ t, ∀ j ∈ S, Measurable (fun y => r t y j))
    (hd : ∀ y, ∀ j ∈ S, HasDerivAt (fun t => r t y j) (d y j) s)
    (hne : ∀ᵐ y ∂ν, Set.InjOn (r s y) ↑S)
    (hi : Integrable (fun y => envelope (A y) (B y) * W y) ν)
    (hw : ∀ᶠ t in 𝓝 s, ∀ y, (∑ j ∈ S, |r t y j - r s y j|) ≤ W y * |t - s|) :
    HasDerivAt (fun t => ∫ z, payload S u A B (r t) z ∂ν.prod (gaussianReal 0 1))
      (∫ y, flux S u (weighted (A y) (B y)) (r s y) (d y) ∂ν) s := by
  have hp := fun t => prod_int S u ha hb (hr t)
  let M (t : ℝ) (y : Y) := normalSlice S u (A y) (B y) (r t y)
  have he : (fun t => ∫ z, payload S u A B (r t) z ∂ν.prod (gaussianReal 0 1)) =
      fun t => ∫ y, M t y ∂ν := funext fun t => integral_prod _ (hp t)
  rw [he]
  refine integrate_deriv (Eventually.of_forall fun t => (hp t).integral_prod_left)
    (hne.mono fun y hy => normal_deriv S u (A y) (B y) (hd y) hy) hi ?_
  filter_upwards [hw] with t ht
  apply ae_of_all
  intro y
  rw [mul_assoc]
  exact (normal_change _ _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (ht y) (envelope_nonneg _ _))

#print axioms prod_int
#print axioms prod_deriv
end Winter.Fibres
end
end

/- Source file Formal/Lean/WinterAffine.lean -/
section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators Interval
noncomputable section
namespace Winter.Fibres


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every nonconstant affine form is nonzero almost surely. -/
theorem avoid {L : E →L[ℝ] ℝ} (h : L ≠ 0) (c : ℝ) :
    ∀ᵐ y ∂stdGaussian E, L y ≠ c := by
  have hv : (‖L‖ ^ 2).toNNReal ≠ 0 := by
    exact (Real.toNNReal_pos.mpr (pow_pos (norm_pos_iff.mpr h) _)).ne'
  have : NullSingletonClass (gaussianReal 0 (‖L‖ ^ 2).toNNReal) :=
    nullSingletonClass_gaussianReal hv
  have e : (stdGaussian E).map L {c} = 0 := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
    exact measure_singleton _
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton c)] at e
  rw [ae_iff]
  simp only [not_not]
  exact e

variable {J : Type*} (S : Finset J)

def graph (L : J → E →L[ℝ] ℝ) (b : J → ℝ) (y : E) (j : J) := L j y + b j

theorem transverse {L : J → E →L[ℝ] ℝ} {b : J → ℝ}
    (hne : Set.InjOn (fun j => (L j, b j)) ↑S) :
    ∀ᵐ y ∂stdGaussian E, Set.InjOn (graph L b y) ↑S := by
  have h : ∀ᵐ y ∂stdGaussian E, ∀ j ∈ S, ∀ k ∈ S, graph L b y j = graph L b y k → j = k := by
    apply S.eventually_all.mpr
    intro j hj
    apply S.eventually_all.mpr
    intro k hk
    by_cases hL : L j = L k
    · apply Eventually.of_forall
      intro y he
      unfold graph at he
      rw [hL] at he
      exact hne hj hk (Prod.ext hL (add_left_cancel he))
    · filter_upwards [avoid (sub_ne_zero.mpr hL) (b k - b j)] with y hy
      intro he
      exfalso
      apply hy
      rw [sub_apply]
      unfold graph at he
      linarith
  exact h.mono fun _ hy _ hj _ hk => hy _ hj _ hk

variable {L : ℝ → J → E →L[ℝ] ℝ} {b : ℝ → J → ℝ}
    {L' : J → E →L[ℝ] ℝ} {b' : J → ℝ} {s : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem graph_deriv (j : J) (hL : HasDerivAt (fun t => L t j) (L' j) s)
    (hb : HasDerivAt (fun t => b t j) (b' j) s) (y : E) :
    HasDerivAt (fun t => graph (L t) (b t) y j) (graph L' b' y j) s := by
  have h := (hL.clm_apply (hasDerivAt_const s y)).add hb
  simp only [map_zero, add_zero] at h
  exact h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem graph_growth (hL : ∀ j ∈ S, HasDerivAt (fun t => L t j) (L' j) s)
    (hb : ∀ j ∈ S, HasDerivAt (fun t => b t j) (b' j) s) :
    ∃ C D : ℝ, ∀ᶠ t in 𝓝 s, ∀ y : E,
      (∑ j ∈ S, |graph (L t) (b t) y j - graph (L s) (b s) y j|) ≤
        (C * ‖y‖ + D) * |t - s| := by
  have ht : ∀ j, ∃ c d : ℝ, ∀ᶠ t in 𝓝 s, j ∈ S → ∀ y : E,
      |graph (L t) (b t) y j - graph (L s) (b s) y j| ≤ (c * ‖y‖ + d) * |t - s| := by
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨c, _, hc⟩ := (hL j hj).isBigO_sub.exists_pos
      obtain ⟨d, _, hd⟩ := (hb j hj).isBigO_sub.exists_pos
      refine ⟨c, d, ?_⟩
      filter_upwards [hc.bound, hd.bound] with t hl hb'
      intro _ y
      unfold graph
      rw [add_sub_add_comm, ← sub_apply, add_mul, mul_right_comm c,
        ← Real.norm_eq_abs]
      apply (norm_add_le _ _).trans
      rw [← Real.norm_eq_abs]
      exact add_le_add (((L t j - L s j).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right hl (norm_nonneg y))) hb'
    · exact ⟨0, 0, Eventually.of_forall fun _ h => (hj h).elim⟩
  choose c d he using ht
  refine ⟨∑ j ∈ S, c j, ∑ j ∈ S, d j, ?_⟩
  filter_upwards [S.eventually_all.mpr (fun j _ => he j)] with t ht'
  intro y
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => ht' j hj hj y

#print axioms transverse
#print axioms graph_growth
#print axioms graph_deriv


theorem linear_L2 (T : E →L[ℝ] ℝ) (c : ℝ) :
    MemLp (fun y => T y + c) 2 (stdGaussian E) := by
  have h : MemLp id 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have g : MemLp (fun y => T y) 2 (stdGaussian E) :=
    (h.norm.const_mul ‖T‖).mono' T.continuous.aestronglyMeasurable
      (ae_of_all _ fun y => T.le_opNorm y)
  exact g.add (memLp_const c)

theorem graph_int {A B : E → ℝ} (ha : MemLp A 2 (stdGaussian E))
    (hb : MemLp B 2 (stdGaussian E)) (C D : ℝ) :
    Integrable (fun y => envelope (A y) (B y) * (C * ‖y‖ + D)) (stdGaussian E) := by
  have h : MemLp id 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have hW : MemLp (fun y => C * ‖y‖ + D) 2 (stdGaussian E) :=
    (h.norm.const_mul C).add (memLp_const D)
  exact ((ha.abs.add hb.abs).const_mul ((Real.sqrt (2 * Real.pi))⁻¹)).integrable_mul hW

/-- Gaussian shape derivative for affine graphs. Only regularity of the affine
coefficients at the base point and distinctness of the graphs are needed. -/
theorem affine_deriv [DecidableEq J] (u : J → Bool)
    {A B : E → ℝ} (ha : MemLp A 2 (stdGaussian E)) (hb : MemLp B 2 (stdGaussian E))
    (hL : ∀ j ∈ S, HasDerivAt (fun t => L t j) (L' j) s)
    (hc : ∀ j ∈ S, HasDerivAt (fun t => b t j) (b' j) s)
    (hne : Set.InjOn (fun j => (L s j, b s j)) ↑S) :
    HasDerivAt (fun t => ∫ z, payload S u A B (graph (L t) (b t)) z
        ∂(stdGaussian E).prod (gaussianReal 0 1))
      (∫ y, flux S u (weighted (A y) (B y)) (graph (L s) (b s) y)
        (graph L' b' y) ∂stdGaussian E) s := by
  obtain ⟨C, D, hw⟩ := graph_growth S hL hc
  refine prod_deriv S u (ha.integrable (by norm_num)) (hb.integrable (by norm_num))
    (r := fun t => graph (L t) (b t)) (d := graph L' b')
    ?_ ?_ (transverse S hne) (graph_int ha hb C D) hw
  · intro t j _
    exact (L t j).continuous.measurable.add measurable_const
  · intro y j hj
    exact graph_deriv (L := L) (b := b) (L' := L') (b' := b') j (hL j hj) (hc j hj) y

#print axioms affine_deriv
#print axioms linear_L2
end Winter.Fibres
end
end

/- Source file Formal/Lean/WinterScore.lean -/
section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators Interval
noncomputable section
namespace Winter.Fibres

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*}

/-- The gap to competitor j in coordinates (y,q). -/
structure Gaps (J E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  a : J → ℝ
  L : J → E →L[ℝ] ℝ
  b : J → ℝ

namespace Gaps

variable (P : Gaps J E)

def score (j : J) (y : E) (q : ℝ) := P.L j y + P.b j + P.a j * q

def upper (j : J) : Bool := decide (P.a j < 0)

def slopeY (j : J) : E →L[ℝ] ℝ := -(P.a j)⁻¹ • P.L j

def constY (j : J) := -(P.a j)⁻¹ * P.b j

def level := graph P.slopeY P.constY

def wins (S : Finset J) (y : E) (q : ℝ) : ℝ :=
  ∏ j ∈ S, if 0 ≤ P.score j y q then (1:ℝ) else 0

def mass (S : Finset J) (A B : E → ℝ) :=
  ∫ z, (A z.1 + B z.1 * z.2) * P.wins S z.1 z.2 ∂(stdGaussian E).prod (gaussianReal 0 1)

section algebra
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem level_value (j : J) (y : E) : P.level y j = -(P.a j)⁻¹ * (P.L j y + P.b j) := by
  simp only [level, graph, slopeY, constY, smul_apply, smul_eq_mul, mul_add]

theorem residual {j : J} (h : P.a j ≠ 0) (y : E) (q : ℝ) :
    P.score j y q = P.a j * (q - P.level y j) := by
  rw [P.level_value]
  unfold score
  field_simp
  ring

theorem winner_eq {j : J} (h : P.a j ≠ 0) (y : E) {q : ℝ} (hne : q ≠ P.level y j) :
    (if 0 ≤ P.score j y q then (1:ℝ) else 0) = gate (P.upper j) (P.level y j) q := by
  rw [P.residual h]
  rcases h.lt_or_gt with hn|hp <;> rcases hne.lt_or_gt with hq|hq
  · have H := mul_pos_of_neg_of_neg hn (sub_neg.mpr hq)
    simp [gate, upper, hn, hq.le, H.le]
  · have H := mul_neg_of_neg_of_pos hn (sub_pos.mpr hq)
    simp [gate, upper, hn, not_le.mpr hq, not_le.mpr H]
  · have H := mul_neg_of_pos_of_neg hp (sub_neg.mpr hq)
    simp [gate, upper, not_lt.mpr hp.le, hq.le, not_le.mpr H]
  · have H := mul_pos hp (sub_pos.mpr hq)
    simp [gate, upper, not_lt.mpr hp.le, not_le.mpr hq, H.le]

theorem wins_eq {S : Finset J} (h : ∀ j ∈ S, P.a j ≠ 0) (y : E) {q : ℝ}
    (hne : ∀ j ∈ S, q ≠ P.level y j) :
    P.wins S y q = cuts S P.upper (P.level y) q :=
  Finset.prod_congr rfl fun j hj => P.winner_eq (h j hj) y (hne j hj)

end algebra

theorem mass_eq {S : Finset J} (h : ∀ j ∈ S, P.a j ≠ 0) (A B : E → ℝ) :
    P.mass S A B = ∫ z, payload S P.upper A B P.level z
      ∂(stdGaussian E).prod (gaussianReal 0 1) := by
  have H : ∀ᵐ z ∂(stdGaussian E).prod (gaussianReal 0 1), ∀ j ∈ S, z.2 ≠ P.level z.1 j := by
    apply S.eventually_all.mpr
    intro j _
    have c : Continuous (fun z : E × ℝ => P.level z.1 j) :=
      ((P.slopeY j).continuous.comp continuous_fst).add continuous_const
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_snd c).isOpen_compl.measurableSet).mpr
    apply ae_of_all
    intro y
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton (P.level y j)
  exact integral_congr_ae (H.mono fun z hz => congrArg (fun x => (A z.1 + B z.1 * z.2) * x)
    (P.wins_eq h z.1 hz))

variable (V : Gaps J E)

def speedY (j : J) : E →L[ℝ] ℝ :=
  -(P.a j)⁻¹ • V.L j + (-(-V.a j / P.a j ^ 2)) • P.L j

def speed0 (j : J) := -(-V.a j / P.a j ^ 2) * P.b j + -(P.a j)⁻¹ * V.b j

def speed := graph (P.speedY V) (P.speed0 V)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem speed_eq {j : J} (h : P.a j ≠ 0) (y : E) :
    orient (P.upper j) * P.speed V y j = V.score j y (P.level y j) / |P.a j| := by
  rw [P.level_value]
  simp only [score, speed, graph, speedY, speed0, add_apply, smul_apply, smul_eq_mul]
  rcases h.lt_or_gt with hn|hp
  · simp [orient, upper, hn, abs_of_neg hn]
    field_simp
    ring
  · simp [orient, upper, not_lt.mpr hp.le, abs_of_pos hp]
    field_simp
    ring

#print axioms mass_eq
#print axioms speed_eq
end Gaps
end Winter.Fibres
end
end

/- Source file Formal/Lean/WinterMoving.lean -/
section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators Interval
noncomputable section
namespace Winter.Fibres

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*}


namespace Gaps

variable [DecidableEq J] (S : Finset J) (P V : Gaps J E)

/-- The graph measure is expressed over transverse standard Gaussian measure.
The Jacobian for the graph cancels the normal length, leaving 1/|aⱼ|. -/
def face (A B : E → ℝ) (j : J) (y : E) : ℝ :=
  let q := P.level y j
  weighted (A y) (B y) q * P.wins (S.erase j) y q * (V.score j y q / |P.a j|)

def term (A B : E → ℝ) (j : J) (y : E) : ℝ :=
  orient (P.upper j) * (weighted (A y) (B y) (P.level y j)
    * cuts (S.erase j) P.upper (P.level y) (P.level y j) * P.speed V y j)

theorem term_eq (A B : E → ℝ) (h : ∀ j ∈ S, P.a j ≠ 0)
    (hne : Set.InjOn (fun j => (P.slopeY j, P.constY j)) ↑S) {j : J} (hj : j ∈ S) :
    term S P V A B j =ᵐ[stdGaussian E] face S P V A B j := by
  filter_upwards [transverse S hne] with y hy
  have hh : ∀ k ∈ S.erase j, P.a k ≠ 0 := fun k hk => h k (Finset.mem_of_mem_erase hk)
  have he : ∀ k ∈ S.erase j, P.level y j ≠ P.level y k := by
    intro k hk hk'
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hk
    exact ne (hy mem hj hk'.symm)
  simp only [term, face, P.wins_eq hh y he, ← P.speed_eq V (h j hj) y]
  ring

theorem term_int {A B : E → ℝ} (ha : MemLp A 2 (stdGaussian E))
    (hb : MemLp B 2 (stdGaussian E)) (j : J) :
    Integrable (term S P V A B j) (stdGaussian E) := by
  have hc (k : J) : Measurable (fun y => P.level y k) :=
    (P.slopeY k).continuous.measurable.add measurable_const
  have hd : MemLp (fun y => P.speed V y j) 2 (stdGaussian E) :=
    linear_L2 (P.speedY V j) (P.speed0 V j)
  have hh : Measurable (fun y => cuts (S.erase j) P.upper (P.level y) (P.level y j)) := by
    unfold cuts
    refine Finset.measurable_prod _ ?_
    intro k _
    unfold gate
    cases P.upper k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact Measurable.ite (measurableSet_le (hc j) (hc k)) measurable_const measurable_const
  have he : MemLp (fun y => envelope (A y) (B y)) 2 (stdGaussian E) :=
    (ha.abs.add hb.abs).const_mul ((Real.sqrt (2 * Real.pi))⁻¹)
  have hw : MemLp (fun y => weighted (A y) (B y) (P.level y j)) 2 (stdGaussian E) := by
    apply he.mono' _ (ae_of_all _ fun y => weighted_le _ _ _)
    exact ((measurable_gaussianPDFReal _ _).comp (hc j)).aestronglyMeasurable.mul
      (ha.aestronglyMeasurable.add (hb.aestronglyMeasurable.mul (hc j).aestronglyMeasurable))
  have hi := (hw.integrable_mul hd).mul_bdd hh.aestronglyMeasurable (c:=1)
    (ae_of_all _ fun _ => cuts_small _ _ _ _)
  apply (hi.const_mul (orient (P.upper j))).congr
  apply ae_of_all
  intro y
  simp only [term, Pi.mul_apply]
  ring

theorem total {A B : E → ℝ} (ha : MemLp A 2 (stdGaussian E))
    (hb : MemLp B 2 (stdGaussian E)) (h : ∀ j ∈ S, P.a j ≠ 0)
    (hne : Set.InjOn (fun j => (P.slopeY j, P.constY j)) ↑S) :
    (∫ y, flux S P.upper (weighted (A y) (B y)) (P.level y) (P.speed V y) ∂stdGaussian E) =
      ∑ j ∈ S, ∫ y, face S P V A B j y ∂stdGaussian E := by
  change (∫ y, ∑ j ∈ S, term S P V A B j y ∂stdGaussian E) = _
  rw [integral_finsetSum S (fun j _ => term_int S P V ha hb j)]
  exact Finset.sum_congr rfl fun _ hj => integral_congr_ae (term_eq S P V A B h hne hj)

variable {R : ℝ → Gaps J E} {s : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq J] in
theorem uniform_sign (ha : ∀ j ∈ S, HasDerivAt (fun t => (R t).a j) (V.a j) s)
    (h : ∀ j ∈ S, (R s).a j ≠ 0) :
    ∀ᶠ t in 𝓝 s, ∀ j ∈ S, (R t).a j ≠ 0 ∧ (R t).upper j = (R s).upper j := by
  apply S.eventually_all.mpr
  intro j hj
  rcases (h j hj).lt_or_gt with hn|hp
  · filter_upwards [((ha j hj).continuousAt.eventually_lt continuousAt_const hn)] with t ht
    exact ⟨ht.ne, by simp [upper, hn, ht]⟩
  · filter_upwards [continuousAt_const.eventually_lt (ha j hj).continuousAt hp] with t ht
    exact ⟨ht.ne', by simp [upper, not_lt.mpr hp.le, not_lt.mpr ht.le]⟩

/-- Derivative of the Gaussian integral of A(y)+q B(y) over the actual closed
polyhedral cell of nonnegative affine score differences. -/
theorem mass_deriv {A B : E → ℝ} (hA : MemLp A 2 (stdGaussian E))
    (hB : MemLp B 2 (stdGaussian E))
    (ha : ∀ j ∈ S, HasDerivAt (fun t => (R t).a j) (V.a j) s)
    (hL : ∀ j ∈ S, HasDerivAt (fun t => (R t).L j) (V.L j) s)
    (hb : ∀ j ∈ S, HasDerivAt (fun t => (R t).b j) (V.b j) s)
    (h : ∀ j ∈ S, (R s).a j ≠ 0)
    (hne : Set.InjOn (fun j => ((R s).slopeY j, (R s).constY j)) ↑S) :
    HasDerivAt (fun t => (R t).mass S A B)
      (∑ j ∈ S, ∫ y, face S (R s) V A B j y ∂stdGaussian E) s := by
  have hs : ∀ j ∈ S, HasDerivAt (fun t => (R t).slopeY j) ((R s).speedY V j) s := by
    intro j hj
    exact ((ha j hj).fun_inv (h j hj)).neg.smul (hL j hj)
  have hc : ∀ j ∈ S, HasDerivAt (fun t => (R t).constY j) ((R s).speed0 V j) s := by
    intro j hj
    exact ((ha j hj).fun_inv (h j hj)).neg.mul (hb j hj)
  have D := affine_deriv S (R s).upper hA hB
    (L := fun t => (R t).slopeY) (b := fun t => (R t).constY) hs hc hne
  rw [← total S (R s) V hA hB h hne]
  apply D.congr_of_eventuallyEq
  filter_upwards [uniform_sign S V ha h] with t ht
  rw [(R t).mass_eq (fun j hj => (ht j hj).1)]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  unfold payload
  apply congrArg ((A z.1 + B z.1 * z.2) * ·)
  unfold cuts
  apply Finset.prod_congr rfl
  intro j hj
  rw [(ht j hj).2]
  rfl

#print axioms term_int
#print axioms total
#print axioms mass_deriv
end Gaps
end Winter.Fibres
end
end

/- Source file Formal/Lean/WinterPairs.lean -/
section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators Interval
noncomputable section
namespace Winter.Fibres

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*}


namespace Gaps

variable (P T V : Gaps J E)

/-- From an array of affine scores obtain all comparisons for cell i. -/
def versus (i : J) : Gaps J E :=
  ⟨fun j => P.a i - P.a j, fun j => P.L i - P.L j, fun j => P.b i - P.b j⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem versus_score (i j : J) (y : E) (q : ℝ) :
    (P.versus i).score j y q = P.score i y q - P.score j y q := by
  simp only [score, versus, sub_apply]
  ring

variable [Fintype J] [DecidableEq J]

def others (i : J) := Finset.univ.erase i

def testA (i : J) (y : E) := T.L i y + T.b i

def testB (i : J) (_ : E) := T.a i

def moment (i : J) := (P.versus i).mass (others i) (T.testA i) (T.testB i)

def direct (i j : J) :=
  face (others i) (P.versus i) (V.versus i) (T.testA i) (T.testB i) j

def crossing (i j : J) (y : E) : ℝ :=
  let q := (P.versus i).level y j
  gaussianPDFReal 0 1 q * (T.score i y q - T.score j y q)
    * (P.versus i).wins ((others i).erase j) y q
    * ((V.score i y q - V.score j y q) / |P.a i - P.a j|)

def regular : Prop :=
  ∀ i, Set.InjOn (fun j => ((P.versus i).slopeY j, (P.versus i).constY j)) ↑(others i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pair_sum (h : Function.Injective P.a) {i j : J} (hj : j ∈ others i) (y : E) :
    P.direct T V i j y + P.direct T V j i y = P.crossing T V i j y := by
  have ne := (Finset.mem_erase.mp hj).1.symm
  have hi : (P.versus i).a j ≠ 0 := sub_ne_zero.mpr (h.ne ne)
  let q := (P.versus i).level y j
  have hq : (P.versus j).level y i = q := by
    unfold q
    rw [level_value, level_value]
    simp only [versus, sub_apply]
    rw [← neg_sub (P.a i) (P.a j), ← neg_sub (P.L i y) (P.L j y),
      ← neg_sub (P.b i) (P.b j), inv_neg]
    ring
  have tie : P.score i y q = P.score j y q := by
    apply sub_eq_zero.mp
    rw [← P.versus_score, residual _ hi, show q = (P.versus i).level y j from rfl, sub_self,
      mul_zero]
  have hw : (P.versus j).wins ((others j).erase i) y q =
      (P.versus i).wins ((others i).erase j) y q := by
    unfold wins others
    rw [Finset.erase_right_comm]
    apply Finset.prod_congr rfl
    intro k _
    rw [P.versus_score, P.versus_score, tie]
  unfold direct crossing face
  simp only [hq, hw, V.versus_score]
  simp only [weighted, testA, testB, score, q, versus, abs_sub_comm (P.a j) (P.a i)]
  ring

theorem direct_int (h : Function.Injective P.a) (reg : P.regular)
    {i j : J} (hj : j ∈ others i) : Integrable (P.direct T V i j) (stdGaussian E) := by
  have ha : MemLp (T.testA i) 2 (stdGaussian E) := linear_L2 (T.L i) (T.b i)
  have hb : MemLp (T.testB i) 2 (stdGaussian E) := memLp_const _
  have hn : ∀ k ∈ others i, (P.versus i).a k ≠ 0 :=
    fun k hk => sub_ne_zero.mpr (h.ne (Finset.mem_erase.mp hk).1.symm)
  exact (term_int (others i) (P.versus i) (V.versus i) ha hb j).congr
    (term_eq (others i) _ _ _ _ hn (reg i) hj)

theorem symm_sum (h : Function.Injective P.a) (reg : P.regular) :
    (∑ i, ∑ j ∈ others i, ∫ y, P.direct T V i j y ∂stdGaussian E) =
      (1/2:ℝ) * ∑ i, ∑ j ∈ others i, ∫ y, P.crossing T V i j y ∂stdGaussian E := by
  let F (i j : J) := ∫ y, P.direct T V i j y ∂stdGaussian E
  have hw : (∑ i, ∑ j ∈ others i, F j i) = ∑ i, ∑ j ∈ others i, F i j := by
    unfold others
    simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => F j i)]
  have he : (∑ i, ∑ j ∈ others i, ∫ y, P.crossing T V i j y ∂stdGaussian E) =
      ∑ i, ∑ j ∈ others i, (F i j + F j i) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    have hi : i ∈ others j := Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ _⟩
    rw [← integral_add (P.direct_int T V h reg hj) (P.direct_int T V h reg hi)]
    exact integral_congr_ae (ae_of_all _ fun y => (P.pair_sum T V h hj y).symm)
  rw [he]
  simp_rw [Finset.sum_add_distrib, hw]
  unfold F
  ring

variable {R : ℝ → Gaps J E} {s : ℝ}

theorem moment_deriv (i : J)
    (ha : ∀ j, HasDerivAt (fun t => (R t).a j) (V.a j) s)
    (hL : ∀ j, HasDerivAt (fun t => (R t).L j) (V.L j) s)
    (hb : ∀ j, HasDerivAt (fun t => (R t).b j) (V.b j) s)
    (h : Function.Injective (R s).a) (reg : (R s).regular) :
    HasDerivAt (fun t => (R t).moment T i)
      (∑ j ∈ others i, ∫ y, (R s).direct T V i j y ∂stdGaussian E) s :=
  mass_deriv (others i) (V.versus i) (R := fun t => (R t).versus i)
    (A := T.testA i) (B := T.testB i) (linear_L2 (T.L i) (T.b i)) (memLp_const (T.a i))
    (fun j _ => (ha i).sub (ha j)) (fun j _ => (hL i).sub (hL j))
    (fun j _ => (hb i).sub (hb j))
    (fun _ hj => sub_ne_zero.mpr (h.ne (Finset.mem_erase.mp hj).1.symm)) (reg i)

/-- Summing all Gaussian cell moments pairs opposite orientations. The tests T
are arbitrary affine scores, including constants, coordinates and V itself. -/
theorem aggregate (ha : ∀ j, HasDerivAt (fun t => (R t).a j) (V.a j) s)
    (hL : ∀ j, HasDerivAt (fun t => (R t).L j) (V.L j) s)
    (hb : ∀ j, HasDerivAt (fun t => (R t).b j) (V.b j) s)
    (h : Function.Injective (R s).a) (reg : (R s).regular) :
    HasDerivAt (fun t => ∑ i, (R t).moment T i)
      ((1/2:ℝ) * ∑ i, ∑ j ∈ others i, ∫ y, (R s).crossing T V i j y ∂stdGaussian E) s := by
  rw [← (R s).symm_sum T V h reg]
  exact HasDerivAt.fun_sum fun i _ => moment_deriv T V i ha hL hb h reg

#print axioms pair_sum
#print axioms symm_sum
#print axioms moment_deriv
#print axioms aggregate
end Gaps
end Winter.Fibres
end
end
