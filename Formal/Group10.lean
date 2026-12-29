module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Group09
public import Formal.Lean.WinterFaces
public import Formal.Lean.WinterStrict

@[expose] public section

/- Source file Formal/Lean/WinterStrictCells.lean -/
section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators Interval
noncomputable section
namespace Winter.Fibres

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*}


namespace Gaps

variable [Fintype J] [DecidableEq J]

/- A common direction exists without a generic-position assumption on a
family of distinct linear parts. It can be normalized by a nonzero scalar. -/
omit [DecidableEq J] in
theorem generic_direction {R : J → E →L[ℝ] ℝ} (h : Function.Injective R) :
    ∀ᵐ e ∂stdGaussian E, Function.Injective (fun i => R i e) := by
  have H : ∀ᵐ e ∂stdGaussian E, ∀ i j, R i e = R j e → i = j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases ne : i = j
    · exact ae_of_all _ fun _ _ => ne
    filter_upwards [avoid (sub_ne_zero.mpr (h.ne ne)) 0] with e he
    intro hh
    exact (he (by rw [sub_apply, hh, sub_self])).elim
  exact H.mono fun _ he _ _ => he _ _

/-- If two cut graphs coincide, the three scores are ordered on every fibre
by one common slope order or its reverse. The middle one never wins. -/
theorem three_order {a b x y z : ℝ} (ha : 0 < a*x) (hb : 0 < b*x)
    (hy : a*y < 0) (hy' : a*y < b*y) (hz : b*z < 0) (hz' : b*z < a*z) : False := by
  have uy : (a-b)*y < 0 := by rw [sub_mul]; exact sub_neg.mpr hy'
  have uz : (b-a)*z < 0 := by rw [sub_mul]; exact sub_neg.mpr hz'
  rcases mul_pos_iff.mp ha with ⟨ap, xp⟩|⟨an, xn⟩
  · have bp : 0 < b := pos_of_mul_pos_left hb xp.le
    have yn : y < 0 := neg_of_mul_neg_right hy ap.le
    have zn : z < 0 := neg_of_mul_neg_right hz bp.le
    have ab : 0 < a-b := by
      by_contra! h
      exact uy.not_ge (mul_nonneg_of_nonpos_of_nonpos h yn.le)
    exact uz.not_ge (mul_nonneg_of_nonpos_of_nonpos (by linarith) zn.le)
  · have bn : b < 0 := by
      by_contra! h
      exact hb.not_ge (mul_nonpos_of_nonneg_of_nonpos h xn.le)
    have yp : 0 < y := by
      by_contra! h
      exact hy.not_ge (mul_nonneg_of_nonpos_of_nonpos an.le h)
    have zp : 0 < z := by
      by_contra! h
      exact hz.not_ge (mul_nonneg_of_nonpos_of_nonpos bn.le h)
    have ab : a-b < 0 := neg_of_mul_neg_left uy yp.le
    exact uz.not_ge (mul_nonneg (by linarith) zp.le)

variable (P T V : Gaps J E)

def strictCells : Prop :=
  ∀ i, ∃ y q, ∀ j, j ≠ i → P.score j y q < P.score i y q

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem regular_of_strict (h : Function.Injective P.a) (hw : P.strictCells) :
    P.regular := by
  intro i j hj k hk he
  by_contra ne
  have ji := (Finset.mem_erase.mp hj).1
  have ki := (Finset.mem_erase.mp hk).1
  let G := P.versus i
  have hj0 : G.a j ≠ 0 := sub_ne_zero.mpr (h.ne ji.symm)
  have hk0 : G.a k ≠ 0 := sub_ne_zero.mpr (h.ne ki.symm)
  have lv (y : E) : G.level y j = G.level y k := by
    have e : (G.slopeY j, G.constY j) = (G.slopeY k, G.constY k) := he
    simp only [level, graph, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  have ej (y : E) (q : ℝ) :
      G.a j * (q - G.level y j) = P.score i y q - P.score j y q := by
    rw [← G.residual hj0]
    exact P.versus_score _ _ _ _
  have ek (y : E) (q : ℝ) :
      G.a k * (q - G.level y j) = P.score i y q - P.score k y q := by
    rw [lv y, ← G.residual hk0]
    exact P.versus_score _ _ _ _
  obtain ⟨x, p, hx⟩ := hw i
  obtain ⟨y, q, hy⟩ := hw j
  obtain ⟨z, r, hz⟩ := hw k
  apply three_order (a := G.a j) (b := G.a k)
    (x := p - G.level x j) (y := q - G.level y j) (z := r - G.level z j)
  · rw [ej]; exact sub_pos.mpr (hx j ji)
  · rw [ek]; exact sub_pos.mpr (hx k ki)
  · rw [ej]; exact sub_neg.mpr (hy i ji.symm)
  · rw [ej, ek]; exact sub_lt_sub_left (hy k (Ne.symm ne)) _
  · rw [ek]; exact sub_neg.mpr (hz i ki.symm)
  · rw [ek, ej]; exact sub_lt_sub_left (hz j ne) _

/-- Aggregated form with only differentiability of the coefficients, a common
nonvertical direction, and a point of strict victory for each score. -/
theorem strict_aggregate {R : ℝ → Gaps J E} {s : ℝ}
    (ha : ∀ j, HasDerivAt (fun t => (R t).a j) (V.a j) s)
    (hL : ∀ j, HasDerivAt (fun t => (R t).L j) (V.L j) s)
    (hb : ∀ j, HasDerivAt (fun t => (R t).b j) (V.b j) s)
    (h : Function.Injective (R s).a) (hw : (R s).strictCells) :
    HasDerivAt (fun t => ∑ i, (R t).moment T i)
      ((1/2:ℝ) * ∑ i, ∑ j ∈ others i, ∫ y, (R s).crossing T V i j y ∂stdGaussian E) s :=
  aggregate T V ha hL hb h ((R s).regular_of_strict h hw)

#print axioms generic_direction
#print axioms regular_of_strict
#print axioms strict_aggregate
end Gaps
end Winter.Fibres
end
end

/- Source file Formal/Lean/WinterPositive.lean -/
section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators Interval
noncomputable section
namespace Winter.Fibres

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*}


namespace Gaps

variable [Fintype J] [DecidableEq J] (P T V : Gaps J E)

/-- The integral of the true closed winning cell with constant test one. -/
def probability (i : J) : ℝ :=
  (P.versus i).mass (others i) (fun _ => 1) (fun _ => 0)

theorem no_ties (h : Function.Injective P.a) (i : J) :
    ∀ᵐ z ∂(stdGaussian E).prod (gaussianReal 0 1),
      ∀ j ∈ others i, P.score i z.1 z.2 ≠ P.score j z.1 z.2 := by
  apply (others i).eventually_all.mpr
  intro j hj
  let G := P.versus i
  have hn : G.a j ≠ 0 := sub_ne_zero.mpr (h.ne (Finset.mem_erase.mp hj).1.symm)
  have hc : Continuous (fun z : E × ℝ => G.level z.1 j) :=
    ((G.slopeY j).continuous.comp continuous_fst).add continuous_const
  have hz : ∀ᵐ z ∂(stdGaussian E).prod (gaussianReal 0 1), z.2 ≠ G.level z.1 j := by
    apply (Measure.ae_prod_iff_ae_ae
      (isClosed_eq continuous_snd hc).isOpen_compl.measurableSet).mpr
    apply ae_of_all
    intro y
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton (G.level y j)
  filter_upwards [hz] with z hq
  apply sub_ne_zero.mp
  rw [← P.versus_score, G.residual hn]
  exact mul_ne_zero hn (sub_ne_zero.mpr hq)

theorem strict_of_probability (h : Function.Injective P.a)
    (hp : ∀ i, P.probability i ≠ 0) : P.strictCells := by
  intro i
  by_contra! hwin
  apply hp i
  unfold probability mass
  suffices hh : (fun z : E × ℝ => (1 + 0 * z.2) * (P.versus i).wins (others i) z.1 z.2)
      =ᵐ[(stdGaussian E).prod (gaussianReal 0 1)] (fun _ => 0) by
    rw [integral_congr_ae hh, integral_zero]
  filter_upwards [P.no_ties h i] with z hz
  obtain ⟨j, ne, hle⟩ := hwin z.1 z.2
  have hj : j ∈ others i := Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩
  have lt := lt_of_le_of_ne hle (hz j hj)
  have hw : (P.versus i).wins (others i) z.1 z.2 = 0 := by
    apply Finset.prod_eq_zero hj
    rw [P.versus_score, ite_eq_right (not_le.mpr (sub_neg.mpr lt))]
  rw [hw, mul_zero]

/-- Every label has nonzero mass. No assumption on triple ties, integrability,
or persistence of active interfaces is required. -/
theorem aggregate_nonzero {R : ℝ → Gaps J E} {s : ℝ}
    (ha : ∀ j, HasDerivAt (fun t => (R t).a j) (V.a j) s)
    (hL : ∀ j, HasDerivAt (fun t => (R t).L j) (V.L j) s)
    (hb : ∀ j, HasDerivAt (fun t => (R t).b j) (V.b j) s)
    (h : Function.Injective (R s).a) (hp : ∀ i, (R s).probability i ≠ 0) :
    HasDerivAt (fun t => ∑ i, (R t).moment T i)
      ((1/2:ℝ) * ∑ i, ∑ j ∈ others i, ∫ y, (R s).crossing T V i j y ∂stdGaussian E) s :=
  strict_aggregate T V ha hL hb h ((R s).strict_of_probability h hp)

#print axioms no_ties
#print axioms strict_of_probability
#print axioms aggregate_nonzero
end Gaps
end Winter.Fibres
end
end

/- Source file Formal/Lean/WinterDrift.lean -/
section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators Interval
noncomputable section
namespace Winter.Fibres


/-- Completing the square for the one-dimensional standard Gaussian law. -/
theorem tilt (g : ℝ → ℝ) (t : ℝ) :
    Real.exp (t^2/2) * (∫ q, g (q+t) ∂gaussianReal 0 1) =
      ∫ q, Real.exp (t*q) * g q ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  rw [← integral_add_right_eq_self (fun q => gaussianPDFReal 0 1 q • (Real.exp (t*q)*g q)) t]
  apply integral_congr_ae
  apply ae_of_all
  intro q
  have eq : Real.exp (t^2/2) * Real.exp (-(q^2)/2) =
      Real.exp (-((q+t)^2)/2) * Real.exp (t*(q+t)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  linear_combination (Real.sqrt (2 * Real.pi))⁻¹ * g (q+t) * eq

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

def shifted (ν : Measure Y) (F : Y × ℝ → ℝ) (t : ℝ) :=
  ∫ z, F (z.1, z.2+t) ∂ν.prod (gaussianReal 0 1)

theorem tilted {F : Y × ℝ → ℝ} (hm : Measurable F) (hb : ∀ z, ‖F z‖ ≤ 1) (t : ℝ) :
    Real.exp (t^2/2) * shifted ν F t =
      ∫ z, Real.exp (t*z.2) * F z ∂ν.prod (gaussianReal 0 1) := by
  have hi : Integrable (fun z : Y × ℝ => F (z.1, z.2+t)) (ν.prod (gaussianReal 0 1)) :=
    (integrable_const (1:ℝ)).mono'
      (hm.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).aestronglyMeasurable
      (ae_of_all _ fun _ => hb _)
  have he : Integrable (fun z : Y × ℝ => Real.exp (t*z.2) * F z) (ν.prod (gaussianReal 0 1)) :=
    ((integrable_exp_mul_gaussianReal t).comp_snd ν).mul_bdd hm.aestronglyMeasurable
      (ae_of_all _ hb)
  rw [shifted, integral_prod _ hi, integral_prod _ he, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => tilt (fun q => F (y,q)) t)

/-- Gaussian integration by parts by translation. The exponential lies above its
tangent for either sign of t. Equality at zero determines the derivative without
differentiating a discontinuous indicator pointwise. -/
theorem stein {F : Y × ℝ → ℝ} (hm : Measurable F) (hb : ∀ z, ‖F z‖ ≤ 1)
    (hp : ∀ z, 0 ≤ F z) {d : ℝ} (hd : HasDerivAt (shifted ν F) d 0) :
    (∫ z, z.2 * F z ∂ν.prod (gaussianReal 0 1)) = d := by
  let m := ∫ z, z.2 * F z ∂ν.prod (gaussianReal 0 1)
  let A (t : ℝ) := Real.exp (t^2/2) * shifted ν F t - t * m
  have hf : Integrable F (ν.prod (gaussianReal 0 1)) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  have hq : Integrable id (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hi : Integrable (fun z => z.2 * F z) (ν.prod (gaussianReal 0 1)) :=
    (hq.comp_snd ν).mul_bdd hm.aestronglyMeasurable (ae_of_all _ hb)
  have hmin : IsLocalMin A 0 := by
    refine Eventually.of_forall fun t => ?_
    have he : Integrable (fun z : Y × ℝ => Real.exp (t*z.2) * F z) (ν.prod (gaussianReal 0 1)) :=
      ((integrable_exp_mul_gaussianReal t).comp_snd ν).mul_bdd hm.aestronglyMeasurable
        (ae_of_all _ hb)
    change A 0 ≤ A t
    unfold A
    rw [tilted hm hb, tilted hm hb]
    simp only [zero_mul, Real.exp_zero, one_mul, sub_zero]
    rw [le_sub_iff_add_le, show t * m =
        ∫ z, t * (z.2 * F z) ∂ν.prod (gaussianReal 0 1) from (integral_const_mul _ _).symm,
      ← integral_add hf (hi.const_mul t)]
    apply integral_mono (hf.add (hi.const_mul t)) he
    intro z
    calc
      _ = (t*z.2 + 1) * F z := by simp only [Pi.add_apply, add_mul, one_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (hp z)
  have hg : HasDerivAt (fun t : ℝ => Real.exp (t^2/2)) 0 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).div_const 2).exp
  have hA : HasDerivAt A (d - m) 0 := by
    have H := (hg.fun_mul hd).sub ((hasDerivAt_id' (0:ℝ)).mul_const m)
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div, Real.exp_zero, zero_mul,
      zero_add, one_mul] at H
    exact H
  exact (sub_eq_zero.mp (hmin.hasDerivAt_eq_zero hA)).symm

#print axioms tilt
#print axioms tilted
#print axioms stein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*}


namespace Gaps

variable [Fintype J] [DecidableEq J] (P : Gaps J E)

/-- Translate scores in the q direction. -/
def translate (t : ℝ) : Gaps J E :=
  ⟨P.a, P.L, fun i => P.b i + t * P.a i⟩

def scalar (w : J → ℝ) : Gaps J E :=
  ⟨fun _ => 0, fun _ => 0, w⟩

def qtest : Gaps J E :=
  ⟨fun _ => 1, fun _ => 0, fun _ => 0⟩

def cell (i : J) (z : E × ℝ) : ℝ := (P.versus i).wins (others i) z.1 z.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype J] [DecidableEq J] in
theorem translate_zero : P.translate 0 = P := by
  simp [translate]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype J] [DecidableEq J] in
theorem score_translate (i : J) (y : E) (q t : ℝ) :
    (P.translate t).score i y q = P.score i y (q+t) := by
  simp only [translate, score]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cell_translate (i : J) (z : E × ℝ) (t : ℝ) :
    (P.translate t).cell i z = P.cell i (z.1,z.2+t) := by
  simp only [cell, wins, versus_score, score_translate]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cell_zero_one (i : J) (z : E × ℝ) : P.cell i z = 0 ∨ P.cell i z = 1 := by
  by_cases h : ∀ j ∈ others i, 0 ≤ (P.versus i).score j z.1 z.2
  · right
    exact Finset.prod_eq_one fun j hj => ite_eq_left (h j hj)
  · left
    push Not at h
    obtain ⟨j,hj,hj'⟩ := h
    exact Finset.prod_eq_zero hj (ite_eq_right (not_le.mpr hj'))

omit [FiniteDimensional ℝ E] in
theorem cell_meas (i : J) : Measurable (P.cell i) := by
  unfold cell wins
  refine Finset.measurable_prod _ ?_
  intro j _
  apply Measurable.ite _ measurable_const measurable_const
  have hc : Continuous (fun z : E × ℝ => (P.versus i).score j z.1 z.2) := by
    unfold score
    fun_prop
  exact measurableSet_le measurable_const hc.measurable

omit [BorelSpace E] in
theorem translate_probability (i : J) :
    (fun t => (P.translate t).probability i) =
      shifted (stdGaussian E) (P.cell i) := by
  funext t
  unfold probability mass shifted
  apply integral_congr_ae
  apply ae_of_all
  intro z
  simp only [zero_mul, add_zero, one_mul]
  exact P.cell_translate i z t

omit [BorelSpace E] in
theorem translate_moment (i : J) (w : J → ℝ) :
    (fun t => (P.translate t).moment (scalar w) i) =
      fun t => w i * (P.translate t).probability i := by
  funext t
  simp only [moment, mass, scalar, testA, testB, probability, zero_apply, zero_add,
    zero_mul, add_zero, one_mul, integral_const_mul]

omit [BorelSpace E] in
theorem qmoment (i : J) :
    P.moment qtest i =
      ∫ z, z.2 * P.cell i z ∂(stdGaussian E).prod (gaussianReal 0 1) := by
  simp only [moment, mass, qtest, testA, testB, cell, zero_apply, zero_add, one_mul]

theorem cell_drift (h : Function.Injective P.a) (hp : ∀ i, P.probability i ≠ 0) (i : J) :
    HasDerivAt (fun t => (P.translate t).probability i) (P.moment qtest i) 0 := by
  have reg := P.regular_of_strict h (P.strict_of_probability h hp)
  have D := moment_deriv (scalar (fun _ => 1)) (scalar P.a) i (R := P.translate) (s := 0)
    (fun j => hasDerivAt_const _ _) (fun j => hasDerivAt_const _ _)
    (fun j => by
      have hh := ((hasDerivAt_id' (0:ℝ)).mul_const (P.a j)).const_add (P.b j)
      rw [one_mul] at hh
      exact hh)
    (by rw [translate_zero]; exact h)
    (by rw [translate_zero]; exact reg)
  rw [translate_moment] at D
  simp only [one_mul, translate_probability] at D
  rw [translate_probability, qmoment, stein (P.cell_meas i)
    (fun z => by rcases P.cell_zero_one i z with hz|hz <;> simp [hz])
    (fun z => by rcases P.cell_zero_one i z with hz|hz <;> simp [hz]) D]
  exact D

#print axioms cell_drift


/-- Projected Gaussian weight of the common facet, possibly zero. -/
def faceDensity (i j : J) (y : E) : ℝ :=
  let q := (P.versus i).level y j
  gaussianPDFReal 0 1 q * (P.versus i).wins ((others i).erase j) y q / |P.a i - P.a j|

def weight (i j : J) : ℝ := ∫ y, P.faceDensity i j y ∂stdGaussian E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem density_nonneg (i j : J) (y : E) : 0 ≤ P.faceDensity i j y := by
  apply div_nonneg _ (abs_nonneg _)
  apply mul_nonneg (gaussianPDFReal_nonneg _ _ _)
  apply Finset.prod_nonneg
  intro k _
  split <;> norm_num

omit [BorelSpace E] in
theorem weight_nonneg (i j : J) : 0 ≤ P.weight i j :=
  integral_nonneg (P.density_nonneg i j)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem drift_direct (w : J → ℝ) (i j : J) (y : E) :
    P.direct (scalar w) (scalar P.a) i j y = P.faceDensity i j y * (w i * (P.a i - P.a j)) := by
  simp only [direct, face, faceDensity, sub_self, weighted, testA, testB, score,
    scalar, zero_apply, zero_add, zero_mul, add_zero, versus]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem drift_crossing (w : J → ℝ) (i j : J) (y : E) :
    P.crossing (scalar w) (scalar P.a) i j y =
      P.faceDensity i j y * ((w i - w j) * (P.a i - P.a j)) := by
  simp only [crossing, faceDensity, score, scalar, zero_apply, zero_add, zero_mul, add_zero]
  ring

/-- Longitudinal component of the Gaussian moment of one cell. -/
theorem cell_flux (h : Function.Injective P.a) (hp : ∀ i, P.probability i ≠ 0) (i : J) :
    P.moment qtest i = ∑ j ∈ others i, P.weight i j * (P.a i - P.a j) := by
  have reg := P.regular_of_strict h (P.strict_of_probability h hp)
  have D := moment_deriv (scalar (fun _ => 1)) (scalar P.a) i (R := P.translate) (s := 0)
    (fun j => hasDerivAt_const _ _) (fun j => hasDerivAt_const _ _)
    (fun j => by
      have hh := ((hasDerivAt_id' (0:ℝ)).mul_const (P.a j)).const_add (P.b j)
      rw [one_mul] at hh
      exact hh)
    (by rw [translate_zero]; exact h)
    (by rw [translate_zero]; exact reg)
  rw [translate_moment, translate_zero] at D
  simp only [drift_direct, one_mul, integral_mul_const] at D
  exact (P.cell_drift h hp i).unique D

/-- Flux identity in the longitudinal direction, summed with arbitrary
coefficients. The factor 1/2 counts each unordered interface once. -/
theorem longitudinal_flux (h : Function.Injective P.a)
    (hp : ∀ i, P.probability i ≠ 0) (w : J → ℝ) :
    (∑ i, w i * P.moment qtest i) =
      (1/2:ℝ) * ∑ i, ∑ j ∈ others i, P.weight i j * ((w i - w j) * (P.a i - P.a j)) := by
  have D := aggregate_nonzero (scalar w) (scalar P.a) (R := P.translate) (s := 0)
    (fun j => hasDerivAt_const _ _) (fun j => hasDerivAt_const _ _)
    (fun j => by
      have hh := ((hasDerivAt_id' (0:ℝ)).mul_const (P.a j)).const_add (P.b j)
      rw [one_mul] at hh
      exact hh)
    (by rw [translate_zero]; exact h)
    (by rw [translate_zero]; exact hp)
  rw [translate_zero] at D
  have H (i : J) : HasDerivAt (fun t => (P.translate t).moment (scalar w) i)
      (w i * P.moment qtest i) 0 := by
    rw [translate_moment]
    exact (P.cell_drift h hp i).const_mul (w i)
  simp only [drift_crossing, integral_mul_const] at D
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => H i)).unique D

#print axioms weight_nonneg
#print axioms cell_flux
#print axioms longitudinal_flux
end Gaps
end Winter.Fibres
end
end

/- Source file Formal/Lean/WinterDriftCharts.lean -/
section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators Interval
noncomputable section
namespace Winter.Fibres

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*}


namespace Gaps

variable [Fintype J] [DecidableEq J] (P : Gaps J E)

def delta (j i : J) : ℝ := if i = j then 1 else 0

def raiseScore (j : J) (t : ℝ) : Gaps J E :=
  ⟨P.a, P.L, fun i => P.b i + t * delta j i⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype J] in
theorem raise_zero (j : J) : P.raiseScore j 0 = P := by simp [raiseScore]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem direct_delta (w : J → ℝ) (i j : J) (y : E) :
    P.direct (scalar (fun _ => 1)) (scalar w) i j y = P.faceDensity i j y * (w i - w j) := by
  simp only [direct, face, faceDensity, weighted, testA, testB, score,
    scalar, zero_apply, zero_add, zero_mul, add_zero, versus, sub_self]
  ring

/-- The off-diagonal mass derivative determines the interface weight.
Consequently a change of Gaussian chart cannot change that weight. -/
theorem weight_from_probability (h : Function.Injective P.a)
    (hp : ∀ i, P.probability i ≠ 0) {i j : J} (ne : i ≠ j) :
    HasDerivAt (fun t => (P.raiseScore j t).probability i) (-P.weight i j) 0 := by
  have reg := P.regular_of_strict h (P.strict_of_probability h hp)
  have D := moment_deriv (scalar (fun _ => 1)) (scalar (delta j)) i
    (R := P.raiseScore j) (s := 0)
    (fun k => hasDerivAt_const _ _) (fun k => hasDerivAt_const _ _)
    (fun k => by
      have hh := ((hasDerivAt_id' (0:ℝ)).mul_const (delta j k)).const_add (P.b k)
      rw [one_mul] at hh
      exact hh)
    (by rw [raise_zero]; exact h)
    (by rw [raise_zero]; exact reg)
  rw [raise_zero] at D
  simp only [direct_delta, integral_mul_const] at D
  have hm (t : ℝ) : (P.raiseScore j t).moment (scalar (fun _ => 1)) i =
      (P.raiseScore j t).probability i := by
    simp only [moment, mass, testA, testB, scalar, probability, zero_apply, zero_add]
  simp_rw [hm] at D
  have hj : j ∈ others i := Finset.mem_erase.mpr ⟨ne.symm, Finset.mem_univ _⟩
  rw [Finset.sum_eq_single_of_mem j hj (by
    intro k _ hkj
    simp [delta, hkj, ne])] at D
  simpa only [delta, ite_eq_right ne, ↓reduceIte, zero_sub, mul_neg, mul_one, weight] using D

theorem weight_chart (Q : Gaps J E) (h : Function.Injective P.a) (g : Function.Injective Q.a)
    (hp : ∀ i, P.probability i ≠ 0) (hq : ∀ i, Q.probability i ≠ 0)
    {i j : J} (ne : i ≠ j)
    (e : ∀ᶠ t in 𝓝 (0:ℝ), (P.raiseScore j t).probability i = (Q.raiseScore j t).probability i) :
    P.weight i j = Q.weight i j := by
  exact neg_injective ((P.weight_from_probability h hp ne).unique
    ((Q.weight_from_probability g hq ne).congr_of_eventuallyEq e))

omit [BorelSpace E] in
theorem weight_symm (h : Function.Injective P.a) (i j : J) :
    P.weight i j = P.weight j i := by
  by_cases ne : i = j
  · rw [ne]
  have hj : j ∈ others i := Finset.mem_erase.mpr ⟨Ne.symm ne, Finset.mem_univ _⟩
  apply integral_congr_ae
  apply ae_of_all
  intro y
  have hp := P.pair_sum (scalar (fun _ => 1)) (scalar P.a) h hj y
  rw [drift_direct, drift_direct, drift_crossing] at hp
  simp only [sub_self, zero_mul, mul_zero, one_mul] at hp
  apply mul_right_cancel₀ (sub_ne_zero.mpr (h.ne ne))
  linear_combination hp

#print axioms weight_from_probability
#print axioms weight_chart
#print axioms weight_symm


open scoped RealInnerProductSpace
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A separating family of coordinate charts. The compatibility hypotheses
involve probabilities of full-dimensional cells, and projections of moments,
never integrals on faces or derivatives. -/
structure Atlas (K : Type*) (P : Gaps J E) (r M : J → W) where
  chart : K → Gaps J E
  axis : K → W
  separates : ∀ x y : W, (∀ k, ⟪axis k,x⟫ = ⟪axis k,y⟫) → x = y
  distinct : ∀ k, Function.Injective (chart k).a
  component : ∀ k i, (chart k).a i = ⟪axis k,r i⟫
  measure : ∀ k i j t, ((chart k).raiseScore j t).probability i =
    (P.raiseScore j t).probability i
  coordinate : ∀ k i, (chart k).moment qtest i = ⟪axis k,M i⟫

variable {K : Type*} {r M : J → W}

theorem vector_flux (h : Function.Injective P.a)
    (hp : ∀ i, P.probability i ≠ 0) (A : Atlas K P r M) (i : J) :
    M i = ∑ j ∈ others i, P.weight i j • (r i - r j) := by
  apply A.separates
  intro k
  have hn : ∀ j, (A.chart k).probability j ≠ 0 := by
    intro j
    have H := A.measure k j j 0
    rw [raise_zero, raise_zero] at H
    exact H ▸ hp j
  rw [← A.coordinate, cell_flux _ (A.distinct k) hn, inner_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [real_inner_smul_right, inner_sub_right, A.component, A.component,
    weight_chart _ P (A.distinct k) h hn hp (Finset.mem_erase.mp hj).1.symm
      (Eventually.of_forall (A.measure k i j))]

/-- Full vector flux in ordered-pair notation. A chart need only match the
underlying cells and the coordinate projection of their moments. -/
theorem sum_flux (h : Function.Injective P.a)
    (hp : ∀ i, P.probability i ≠ 0) (A : Atlas K P r M) (z : J → W) :
    (∑ i, ⟪z i,M i⟫) =
      (1/2:ℝ) * ∑ i, ∑ j ∈ others i, P.weight i j * ⟪z i-z j,r i-r j⟫ := by
  let F (i j : J) := P.weight i j * ⟪z i,r i-r j⟫
  have hw : (∑ i, ∑ j ∈ others i, F j i) = ∑ i, ∑ j ∈ others i, F i j := by
    unfold others
    simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => F j i)]
  have he (i j : J) : P.weight i j * ⟪z i-z j,r i-r j⟫ = F i j + F j i := by
    unfold F
    rw [P.weight_symm h j i, inner_sub_left, ← neg_sub (r i) (r j), inner_neg_right]
    ring
  simp_rw [he, Finset.sum_add_distrib, hw]
  unfold F
  simp_rw [P.vector_flux h hp A, inner_sum, real_inner_smul_right]
  ring

#print axioms vector_flux
#print axioms sum_flux
end Gaps
end Winter.Fibres
end
end

/- Source file Formal/Lean/WinterNormals.lean -/
section

open Set WinterFaces
noncomputable section
namespace WinterNormals
set_option maxHeartbeats 900000
variable {F W : Type} [AddCommGroup W] [Module ℝ W]
abbrev Cov (W : Type) [AddCommGroup W] [Module ℝ W] := W →ₗ[ℝ] ℝ
def Triple (S : Submodule ℝ W) (u v w : Cov W) : Set W :=
  {z | z ∈ S ∧ ((u z = 0 ∧ v z = 0) ∨ (u z = 0 ∧ w z = 0) ∨ (v z = 0 ∧ w z = 0))}

theorem generate (S : Submodule ℝ W) (u v w : Cov W) (a b : W)
    (ha : a ∈ S) (hb : b ∈ S)
    (da : u a = 1 ∧ v a = 0 ∧ w a = 0) (db : u b = 0 ∧ v b = 1 ∧ w b = 0) :
    S = Submodule.span ℝ (Triple S u v w) := by
  let T := Submodule.span ℝ (Triple S u v w)
  apply le_antisymm
  · intro z hz
    have ax : a ∈ T := Submodule.subset_span (s := Triple S u v w) ⟨ha,Or.inr (Or.inr da.2)⟩
    have bx : b ∈ T := Submodule.subset_span (s := Triple S u v w)
       ⟨hb,Or.inr (Or.inl ⟨db.1,db.2.2⟩)⟩
    let d := z - u z • a - v z • b
    have hd : d ∈ S := S.sub_mem (S.sub_mem hz (S.smul_mem _ ha)) (S.smul_mem _ hb)
    have dx : d ∈ T := Submodule.subset_span (s := Triple S u v w)
       ⟨hd,Or.inl (by simp [d,da.1,da.2.1,db.1,db.2.1])⟩
    have e : d + v z • b + u z • a = z := by simp [d]
    exact e ▸ T.add_mem (T.add_mem dx (T.smul_mem _ bx)) (T.smul_mem _ ax)
  · exact Submodule.span_le.mpr fun _ h => h.1

theorem pair {S : Submodule ℝ W} {u v w : Cov W} {x y : W}
    (hx : x ∈ Triple S u v w) (hy : y ∈ Triple S u v w) :
    (u x = 0 ∧ u y = 0) ∨ (v x = 0 ∧ v y = 0) ∨ (w x = 0 ∧ w y = 0) := by
  rcases hx.2 with a|a|a <;> rcases hy.2 with b|b|b <;> tauto


/-- Two independent directions can be chosen in one facet of dimension
at least two. The other normals separate every nonzero vector. -/
structure Facets (dim : F → ℕ) (plane : F → Submodule ℝ W) (f : F) where
  N : F → Cov W
  adj : F → Prop
  lower : ∀ i, adj i → dim i < dim f
  kernel : ∀ i, adj i → ∀ x ∈ plane f, N i x = 0 → x ∈ plane i
  sep : ∀ x ∈ plane f, x ≠ 0 → ∃ i, adj i ∧ N i x ≠ 0
  two : ∃ k x y, adj k ∧ x ∈ plane f ∧ y ∈ plane f ∧ N k x = 0 ∧ N k y = 0 ∧
                   y ≠ 0 ∧ ∀ t : ℝ, x ≠ t • y

variable {dim : F → ℕ} {plane : F → Submodule ℝ W} {f : F}

theorem reduction (D : Facets dim plane f) :
    ∃ s : Set W, plane f = Submodule.span ℝ s ∧
      ∀ x ∈ s, ∀ y ∈ s, ∃ g, dim g < dim f ∧ x ∈ plane g ∧ y ∈ plane g := by
  obtain ⟨k,x,y,hk,hx,hy,kx,ky,nz,lin⟩ := D.two
  obtain ⟨j,hj,jn⟩ := D.sep y hy nz
  let S := plane f
  let t := D.N j x / D.N j y
  let z := x - t • y
  have hz : z ∈ S := S.sub_mem hx (S.smul_mem t hy)
  have zn : z ≠ 0 := sub_ne_zero.mpr (lin t)
  have jz : D.N j z = 0 := by
    simp [z,t,div_mul_cancel₀ _ jn]
  have kz : D.N k z = 0 := by simp [z,kx,ky]
  obtain ⟨i,hi,inon⟩ := D.sep z hz zn
  let a := (D.N i z)⁻¹ • z
  have ha : a ∈ S := S.smul_mem _ hz
  have ia : D.N i a = 1 := by simp [a,inon]
  have ja : D.N j a = 0 := by simp [a,jz]
  have ka : D.N k a = 0 := by simp [a,kz]
  let b := (D.N j y)⁻¹ • (y - D.N i y • a)
  have hb : b ∈ S := S.smul_mem _ (S.sub_mem hy (S.smul_mem _ ha))
  have ib : D.N i b = 0 := by simp [b,ia]
  have jb : D.N j b = 1 := by simp [b,ja,jn]
  have kb : D.N k b = 0 := by simp [b,ka,ky]
  refine ⟨_,generate S (D.N i) (D.N j) (D.N k) a b ha hb ⟨ia,ja,ka⟩ ⟨ib,jb,kb⟩,?_⟩
  intro u hu v hv
  rcases pair hu hv with h|h|h
  · exact ⟨i,D.lower i hi,D.kernel i hi u hu.1 h.1,D.kernel i hi v hv.1 h.2⟩
  · exact ⟨j,D.lower j hj,D.kernel j hj u hu.1 h.1,D.kernel j hj v hv.1 h.2⟩
  · exact ⟨k,D.lower k hk,D.kernel k hk u hu.1 h.1,D.kernel k hk v hv.1 h.2⟩

def family (top : F) (dim : F → ℕ) (plane : F → Submodule ℝ W)
    (D : ∀ f, 2 < dim f → Facets dim plane f) : Family F W :=
  ⟨top,dim,plane,fun f h => reduction (D f h)⟩

theorem full (top : F) (D : ∀ f, 2 < dim f → Facets dim plane f)
    (B : Form W) (h : Local B (family top dim plane D)) :
    vanishes B (plane top) :=
  propagate h top

#print axioms generate
#print axioms pair
#print axioms reduction
#print axioms full

/-- The inequalities are centered at any point in the face. The bound
uses an ordinary norm only through its values on nonnegative multiples. -/
theorem separates (S : Submodule ℝ W) (N : F → Cov W) (adj : F → Prop)
    (b : F → ℝ) (size : W → ℝ) (R : ℝ)
    (pos : ∀ i, adj i → 0 ≤ b i)
    (bounded : ∀ y ∈ S, (∀ i, adj i → N i y ≤ b i) → size y ≤ R)
    (definite : ∀ x ∈ S, x ≠ 0 → 0 < size x)
    (scale : ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → size (t • x) = t * size x) :
    ∀ x ∈ S, x ≠ 0 → ∃ i, adj i ∧ N i x ≠ 0 := by
  intro x hx ne
  by_contra h
  have p := definite x hx ne
  let t := (|R| + 1) / size x
  have ht : 0 ≤ t := div_nonneg (by linarith [abs_nonneg R]) p.le
  have u : size (t • x) ≤ R := by
    apply bounded _ (S.smul_mem t hx)
    intro i hi
    have d : N i x = 0 := by
      by_contra bad
      exact h ⟨i,hi,bad⟩
    simpa [map_smul,d] using pos i hi
  rw [scale x hx t ht,show t * size x = |R|+1 from div_mul_cancel₀ _ p.ne'] at u
  linarith [le_abs_self R]

#print axioms separates

/-- Three independent directions in S, no choice of normals or dual basis. -/
def Three (S : Submodule ℝ W) : Prop :=
  ∃ u v w : W, u ∈ S ∧ v ∈ S ∧ w ∈ S ∧ u ≠ 0 ∧
     (∀ s : ℝ, w ≠ s • u) ∧ (∀ t s : ℝ, v ≠ t • w + s • u)

theorem two_from_three (S : Submodule ℝ W) (N : F → Cov W) (adj : F → Prop)
    (sep : ∀ x ∈ S, x ≠ 0 → ∃ i, adj i ∧ N i x ≠ 0) (large : Three S) :
    ∃ k x y, adj k ∧ x ∈ S ∧ y ∈ S ∧ N k x = 0 ∧ N k y = 0 ∧
                   y ≠ 0 ∧ ∀ t : ℝ, x ≠ t • y := by
  obtain ⟨u,v,w,hu,hv,hw,un,wn,vn⟩ := large
  obtain ⟨k,hk,p⟩ := sep u hu un
  let a := N k v / N k u
  let b := N k w / N k u
  refine ⟨k,v - a • u,w - b • u,hk,S.sub_mem hv (S.smul_mem a hu),
      S.sub_mem hw (S.smul_mem b hu),?_,?_,sub_ne_zero.mpr (wn b),?_⟩
  · simp [a,div_mul_cancel₀ _ p]
  · simp [b,div_mul_cancel₀ _ p]
  · intro t h
    apply vn t (a-t*b)
    rw [sub_eq_iff_eq_add.mp h,smul_sub,smul_smul,sub_smul]
    abel

def bounded_family (top : F) (dim : F → ℕ) (plane : F → Submodule ℝ W)
    (N : F → F → Cov W) (adj : F → F → Prop) (b : F → F → ℝ)
    (size : W → ℝ) (R : F → ℝ)
    (definite : ∀ x, x ≠ 0 → 0 < size x)
    (scale : ∀ x, ∀ t : ℝ, 0 ≤ t → size (t • x) = t * size x)
    (pos : ∀ f i, adj f i → 0 ≤ b f i)
    (bounded : ∀ f, 2 < dim f → ∀ y ∈ plane f,
      (∀ i, adj f i → N f i y ≤ b f i) → size y ≤ R f)
    (large : ∀ f, 2 < dim f → Three (plane f))
    (lower : ∀ f i, adj f i → dim i < dim f)
    (kernel : ∀ f i, adj f i → ∀ x ∈ plane f, N f i x = 0 → x ∈ plane i) :
    Family F W :=
  family top dim plane fun f hf =>
    let sep := separates (plane f) (N f) (adj f) (b f) size (R f) (pos f)
        (bounded f hf) (fun x _ => definite x) (fun x _ => scale x)
    ⟨N f,adj f,lower f,kernel f,sep,two_from_three _ _ _ sep (large f hf)⟩

#print axioms two_from_three
#print axioms bounded_family
end WinterNormals
end
end

/- Source file Formal/Lean/WinterCells.lean -/
section

/-!
For finite affine scores, construct an actual full-dimensional winner cell and
its exposed faces.  Dimension always means the finrank of the direction
space. No general-position hypothesis or input about the facet lattice.
-/
open Set WinterFaces WinterNormals Classical
noncomputable section
namespace WinterCells
set_option maxHeartbeats 850000
variable {V W : Type} [AddCommGroup W] [Module ℝ W]

def win (s : Finset V) (g : V → ℝ) : Finset V :=
  s.filter (fun i => ∀ j ∈ s, g j ≤ g i)

theorem wins {s : Finset V} {g : V → ℝ} {i : V} :
    i ∈ win s g ↔ i ∈ s ∧ ∀ j ∈ s, g j ≤ g i := Finset.mem_filter

theorem attained {s : Finset V} (hs : s.Nonempty) (g : V → ℝ) :
    (win s g).Nonempty := by
  obtain ⟨i,hi,h⟩ := s.exists_max_image g hs
  exact ⟨i,wins.mpr ⟨hi,h⟩⟩

theorem tied {s : Finset V} {g : V → ℝ} {i j : V}
    (hi : i ∈ win s g) (hj : j ∈ win s g) : g i = g j :=
  le_antisymm ((wins.mp hj).2 i (wins.mp hi).1) ((wins.mp hi).2 j (wins.mp hj).1)

theorem tied_iff {s : Finset V} {g : V → ℝ} {i j : V}
    (hi : i ∈ win s g) : j ∈ win s g ↔ j ∈ s ∧ g j = g i := by
  refine ⟨fun h => ⟨(wins.mp h).1,tied h hi⟩,?_⟩
  rintro ⟨h,e⟩
  exact wins.mpr ⟨h,fun k hk => ((wins.mp hi).2 k hk).trans_eq e.symm⟩

/-- Step until the first new maximizer, retaining all original maximizers. -/
theorem first_contact {s : Finset V} {g h : V → ℝ} {i : V}
    (hi : i ∈ win s g) (flat : ∀ j ∈ win s g, h j = h i)
    (up : ∃ j ∈ s, h i < h j) :
    ∃ t : ℝ, 0 < t ∧ win s g ⊂ win s (fun k => g k + t * h k) := by
  let a := s.filter (fun j => h i < h j)
  let r (j : V) := (g i - g j) / (h j - h i)
  have ha : a.Nonempty := by
    obtain ⟨j,hj,e⟩ := up
    exact ⟨j,Finset.mem_filter.mpr ⟨hj,e⟩⟩
  obtain ⟨j,hj,best⟩ := a.exists_min_image r ha
  obtain ⟨js,ju⟩ := Finset.mem_filter.mp hj
  have jn : j ∉ win s g := fun m => ju.ne (flat j m).symm
  have jg : g j < g i := lt_of_le_of_ne ((wins.mp hi).2 j js)
      (fun e => jn ((tied_iff hi).mpr ⟨js,e⟩))
  have p : 0 < r j := div_pos (sub_pos.mpr jg) (sub_pos.mpr ju)
  have m : i ∈ win s (fun k => g k + r j * h k) := by
    refine wins.mpr ⟨(wins.mp hi).1,?_⟩
    intro k ks
    by_cases q : h i < h k
    · have e := (le_div_iff₀ (sub_pos.mpr q)).mp
        (best k (Finset.mem_filter.mpr ⟨ks,q⟩))
      linarith
    · exact add_le_add ((wins.mp hi).2 k ks)
        (mul_le_mul_of_nonneg_left (le_of_not_gt q) p.le)
  refine ⟨r j,p,?_,?_⟩
  · intro k hk
    exact (tied_iff m).mpr ⟨(wins.mp hk).1,by simp [tied hk hi,flat k hk]⟩
  · intro bad
    apply jn
    apply bad
    apply (tied_iff m).mpr
    have e : r j * (h j - h i) = g i - g j :=
      div_mul_cancel₀ _ (sub_pos.mpr ju).ne'
    exact ⟨js,by linarith⟩

def plane (p : V → W) (s : Finset V) : Submodule ℝ W :=
  Submodule.span ℝ {v | ∃ i ∈ s, ∃ j ∈ s, p i - p j = v}

theorem chord (p : V → W) {s : Finset V} {i j : V}
    (hi : i ∈ s) (hj : j ∈ s) : p i - p j ∈ plane p s :=
  Submodule.subset_span (s := {v | ∃ i ∈ s, ∃ j ∈ s, p i - p j = v}) ⟨i,hi,j,hj,rfl⟩

theorem planar {s : Finset V} {p : V → W} {d : Cov W}
    (h : ∀ i ∈ s, ∀ j ∈ s, d (p i) = d (p j)) : plane p s ≤ d.ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,j,hj,rfl⟩
  exact LinearMap.mem_ker.mpr (by rw [map_sub,h i hi j hj,sub_self])

theorem plane_mono (p : V → W) {s t : Finset V} (h : s ⊆ t) :
    plane p s ≤ plane p t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,j,hj,rfl⟩
  exact chord p (h hi) (h hj)

theorem separate {S : Submodule ℝ W} {v : W} (h : v ∉ S) :
    ∃ d : Cov W, d v ≠ 0 ∧ S ≤ d.ker := by
  obtain ⟨d,e,m⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨d,e,?_⟩
  intro u hu
  have t : d u ∈ S.map d := ⟨u,hu,rfl⟩
  rw [m] at t
  exact LinearMap.mem_ker.mpr t

def score (p : V → W) (b : V → ℝ) (x : Cov W) (i : V) := x (p i) + b i

theorem maximal (s : Finset V) (p : V → W) (b : V → ℝ)
    (C : Cov W → Prop) (h : ∃ x, C x) :
    ∃ x, C x ∧ ∀ y, C y →
      (win s (score p b y)).card ≤ (win s (score p b x)).card := by
  let A := s.powerset.filter (fun t => ∃ x, C x ∧ win s (score p b x) = t)
  have incl (x) (hx : C x) : win s (score p b x) ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ q => (wins.mp q).1),x,hx,rfl⟩
  obtain ⟨u,hu⟩ := h
  obtain ⟨t,ht,htop⟩ := A.exists_max_image Finset.card ⟨_,incl u hu⟩
  obtain ⟨x,hx,rfl⟩ := (Finset.mem_filter.mp ht).2
  exact ⟨x,hx,fun y hy => htop _ (incl y hy)⟩

/-- A perturbation which respects the constraint and is constant on the
maximal winner set must already be constant throughout the parent. -/
theorem rigidity {s : Finset V} (hs : s.Nonempty) {p : V → W} {b : V → ℝ}
    {x d : Cov W}
    (flat : plane p (win s (score p b x)) ≤ d.ker)
    (bound : ∀ t : ℝ, (win s (score p b (x + t • d))).card ≤
        (win s (score p b x)).card) : plane p s ≤ d.ker := by
  let g := score p b x
  obtain ⟨i,hi⟩ := attained hs g
  have const : ∀ j ∈ win s g, d (p j) = d (p i) := by
    intro j hj
    have e := LinearMap.mem_ker.mp (flat (chord p hj hi))
    rwa [map_sub,sub_eq_zero] at e
  have right (h : V → ℝ) (hc : ∀ j ∈ win s g, h j = h i)
      (hm : ∀ t : ℝ, ∃ r : ℝ, (fun k => g k + t * h k) = score p b (x + r • d)) :
      ∀ j ∈ s, h j ≤ h i := by
    intro j hj
    by_contra! hji
    obtain ⟨t,_,e⟩ := first_contact hi hc ⟨j,hj,hji⟩
    obtain ⟨r,er⟩ := hm t
    rw [er] at e
    exact (not_lt.mpr (bound r)) (Finset.card_lt_card e)
  have f (j : V) (hj : j ∈ s) : d (p j) = d (p i) := by
    apply le_antisymm
    · exact right (fun k => d (p k)) const (fun t =>
        ⟨t,by funext k; simp [g,score]; ring⟩) j hj
    · exact neg_le_neg_iff.mp (right (fun k => -d (p k)) (fun k hk =>
        congrArg Neg.neg (const k hk)) (fun t =>
        ⟨-t,by funext k; simp [g,score]; ring⟩) j hj)
  exact planar (fun j hj k hk => (f j hj).trans (f k hk).symm)

/-- Unrestricted winner maximization produces a genuine full-rank cell
even for arbitrary weights, repeated points, and degenerate configurations. -/
theorem full_cell {s : Finset V} (hs : s.Nonempty) (p : V → W) (b : V → ℝ) :
    ∃ x : Cov W, plane p (win s (score p b x)) = plane p s := by
  obtain ⟨x,_,h⟩ := maximal s p b (fun _ => True) ⟨0,trivial⟩
  refine ⟨x,le_antisymm (plane_mono p (fun _ u => (wins.mp u).1)) ?_⟩
  intro v hv
  by_contra bad
  obtain ⟨d,dn,flat⟩ := separate bad
  exact dn (LinearMap.mem_ker.mp (rigidity hs flat (fun t => h _ trivial) hv))

/-- The maximizers of a linear functional normalized by x(z)=1 can be
enlarged until they form a facet. Its kernel is exact on the parent. -/
theorem facet {s : Finset V} (hs : s.Nonempty) (p : V → W) {z : W}
    (hz : z ∈ plane p s) (nz : z ≠ 0) :
    ∃ x : Cov W, x z = 1 ∧
      plane p (win s (fun i => x (p i))) < plane p s ∧
      ∀ v ∈ plane p s, x v = 0 → v ∈ plane p (win s (fun i => x (p i))) := by
  obtain ⟨x,hx,h⟩ := maximal s p (fun _ => 0) (fun u => u z = 1)
    (Module.Projective.exists_dual_eq_one ℝ nz)
  let t := win s (score p (fun _ => 0) x)
  have xt : plane p t ≤ x.ker := by
    apply planar
    intro i hi j hj
    simpa [score] using tied hi hj
  have lt : plane p t < plane p s := by
    refine lt_of_le_not_ge (plane_mono p (fun _ u => (wins.mp u).1)) ?_
    intro bad
    exact one_ne_zero (hx.symm.trans (LinearMap.mem_ker.mp (xt (bad hz))))
  refine ⟨x,hx,?_⟩
  have e : win s (fun i => x (p i)) = t := by unfold t score; simp
  rw [e]
  refine ⟨lt,?_⟩
  intro v hv xv
  by_contra bad
  obtain ⟨a,an,at'⟩ := separate bad
  let d := a - (a z) • x
  have dz : d z = 0 := by simp [d,hx]
  have dt : plane p t ≤ d.ker := by
    intro u hu
    exact LinearMap.mem_ker.mpr (by simp [d,LinearMap.mem_ker.mp (xt hu),
      LinearMap.mem_ker.mp (at' hu)])
  have r : plane p s ≤ d.ker :=
    rigidity hs dt (fun r => h (x + r • d) (by simp [dz,hx]))
  have dv := LinearMap.mem_ker.mp (r hv)
  exact an (by simpa [d,xv] using dv)

set_option pp.fullNames true in
#print axioms full_cell
set_option pp.fullNames true in
#print axioms facet

open Filter Topology

/-- Lexicographic maximization of two finite scores by a single scalar
perturbation. The first score may have arbitrarily many ties. -/
theorem refine_win {s : Finset V} (hs : s.Nonempty) (g h : V → ℝ) :
    ∃ t : ℝ, 0 < t ∧ win s (fun k => g k + t * h k) = win (win s g) h := by
  obtain ⟨i,hi⟩ := attained (attained hs g) h
  have ig := (wins.mp hi).1
  have is' := (wins.mp ig).1
  let G (j : V) (t : ℝ) := g j + t * h j
  have c (j : V) : Tendsto (G j) (𝓝[>] (0:ℝ)) (𝓝 (g j)) := by
    have d : Continuous (G j) := continuous_const.add (continuous_id.mul continuous_const)
    simpa [G] using (d.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have strict : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j ∈ s, j ∉ win s g → G j t < G i t := by
    apply (eventually_all_finset s).mpr
    intro j js
    by_cases hj : j ∈ win s g
    · exact Eventually.of_forall (fun _ n => (n hj).elim)
    · have lt := lt_of_le_of_ne ((wins.mp ig).2 j js)
        (fun e => hj ((tied_iff ig).mpr ⟨js,e⟩))
      exact ((c j).eventually_lt (c i) lt).mono fun _ q _ => q
  obtain ⟨t,ht,st⟩ := (eventually_mem_nhdsWithin.and strict).exists
  have tp : 0 < t := ht
  have it : i ∈ win s (fun k => g k + t * h k) := by
    refine wins.mpr ⟨is',?_⟩
    intro j js
    by_cases hj : j ∈ win s g
    · exact add_le_add (tied hj ig).le
        (mul_le_mul_of_nonneg_left ((wins.mp hi).2 j hj) tp.le)
    · exact (st j js hj).le
  refine ⟨t,tp,?_⟩
  ext j
  rw [tied_iff it,tied_iff hi]
  constructor
  · rintro ⟨js,e⟩
    have m : j ∈ win s g := by
      by_contra q
      exact (st j js q).ne e
    rw [tied m ig] at e
    exact ⟨m,mul_left_cancel₀ tp.ne' (add_left_cancel e)⟩
  · rintro ⟨m,e⟩
    exact ⟨(wins.mp m).1,by rw [tied m ig,e]⟩

abbrev Face (s : Finset V) (p : V → W) (b : V → ℝ) :=
  {t : Finset V // ∃ x : Cov W, win s (score p b x) = t}

theorem face_nonempty {s : Finset V} (hs : s.Nonempty) {p : V → W} {b : V → ℝ}
    (f : Face s p b) : f.val.Nonempty := by
  obtain ⟨x,hx⟩ := f.property
  rw [← hx]
  exact attained hs _

theorem subface {s : Finset V} (hs : s.Nonempty) {p : V → W} {b : V → ℝ}
    (f : Face s p b) (y : Cov W) : ∃ q : Face s p b, q.val = win f.val (fun i => y (p i)) := by
  obtain ⟨x,hx⟩ := f.property
  obtain ⟨t,_,e⟩ := refine_win hs (score p b x) (fun i => y (p i))
  refine ⟨⟨win f.val (fun i => y (p i)),x + t • y,?_⟩,rfl⟩
  rw [← hx,← e]
  congr 1
  funext k
  simp [score]
  ring

variable [FiniteDimensional ℝ W]

theorem three (S : Submodule ℝ W) (h : 2 < Module.finrank ℝ S) : Three S := by
  have non : S ≠ ⊥ := fun e => by rw [Submodule.finrank_eq_zero.mpr e] at h; omega
  obtain ⟨u,hu,un⟩ := Submodule.exists_mem_ne_zero_of_ne_bot non
  have diff : ¬ S ≤ Submodule.span ℝ ({u} : Set W) := by
    intro bad
    have q := Submodule.finrank_mono bad
    rw [finrank_span_singleton un] at q
    omega
  change ¬ ∀ ⦃w : W⦄, w ∈ S → w ∈ Submodule.span ℝ ({u} : Set W) at diff
  push Not at diff
  obtain ⟨w,hw,wn⟩ := diff
  have big : ¬ S ≤ Submodule.span ℝ ({w,u} : Set W) := by
    intro bad
    have q := Submodule.finrank_mono bad
    have b := finrank_span_le_card (R:=ℝ) ({w,u} : Set W)
    have card : ({w,u} : Set W).toFinset.card ≤ 2 := by
      simpa using (Finset.card_le_two (a:=w) (b:=u))
    exact (not_le.mpr h) (q.trans (b.trans card))
  change ¬ ∀ ⦃v : W⦄, v ∈ S → v ∈ Submodule.span ℝ ({w,u} : Set W) at big
  push Not at big
  obtain ⟨v,hv,vn⟩ := big
  exact ⟨u,v,w,hu,hv,hw,un,fun r e => wn (Submodule.mem_span_singleton.mpr ⟨r,e.symm⟩),
    fun r t e => vn (Submodule.mem_span_pair.mpr ⟨r,t,e.symm⟩)⟩

set_option pp.fullNames true in
#print axioms refine_win
set_option pp.fullNames true in
#print axioms subface
set_option pp.fullNames true in
#print axioms three

variable {s : Finset V} {p : V → W} {b : V → ℝ}

def dim (f : Face s p b) := Module.finrank ℝ (plane p f.val)

def supports (f g : Face s p b) (x : Cov W) : Prop :=
  g.val = win f.val (fun i => x (p i)) ∧ plane p g.val < plane p f.val ∧
  ∀ v ∈ plane p f.val, x v = 0 → v ∈ plane p g.val

omit [FiniteDimensional ℝ W] in
theorem separates_face (hs : s.Nonempty) (f : Face s p b) {z : W}
    (hz : z ∈ plane p f.val) (nz : z ≠ 0) :
    ∃ g : Face s p b, (∃ x, supports f g x) ∧ z ∉ plane p g.val := by
  obtain ⟨x,hx,lt,ker⟩ := facet (face_nonempty hs f) p hz nz
  obtain ⟨g,e⟩ := subface hs f x
  refine ⟨g,⟨x,e,e.symm ▸ lt,?_⟩,?_⟩
  · rw [e]
    exact ker
  · rw [e]
    have k : plane p (win f.val (fun i => x (p i))) ≤ x.ker :=
      planar (fun _ hi _ hj => tied (g := fun i => x (p i)) hi hj)
    exact fun bad => one_ne_zero (hx.symm.trans (LinearMap.mem_ker.mp (k bad)))

/-- Every geometric input of the dimension induction is obtained from
finite scores. Facet normals are selected after constructing the faces. -/
def facets (hs : s.Nonempty) (f : Face s p b) (hf : 2 < dim f) :
    Facets dim (fun g : Face s p b => plane p g.val) f := by
  let adj (g : Face s p b) := ∃ x, supports f g x
  let N (g : Face s p b) : Cov W := if h : adj g then h.choose else 0
  have good (g) (hg : adj g) : supports f g (N g) := by
    simp only [N,dite_eq_left hg]
    exact hg.choose_spec
  have sep : ∀ z ∈ plane p f.val, z ≠ 0 → ∃ g, adj g ∧ N g z ≠ 0 := by
    intro z hz nz
    obtain ⟨g,hg,e⟩ := separates_face hs f hz nz
    exact ⟨g,hg,fun h => e ((good g hg).2.2 z hz h)⟩
  exact ⟨N,adj,fun g hg => Submodule.finrank_lt_finrank_of_lt (good g hg).2.1,
    fun g hg => (good g hg).2.2,sep,two_from_three _ N adj sep (three _ hf)⟩

def top (hs : s.Nonempty) (p : V → W) (b : V → ℝ) : Face s p b :=
  let x := (full_cell hs p b).choose
  ⟨win s (score p b x),x,rfl⟩

def family (hs : s.Nonempty) (p : V → W) (b : V → ℝ) : Family (Face s p b) W :=
  WinterNormals.family (top hs p b) dim (fun f => plane p f.val) (facets hs)

theorem top_plane (hs : s.Nonempty) (p : V → W) (b : V → ℝ) :
    (family hs p b).plane (family hs p b).top = plane p s :=
  (full_cell hs p b).choose_spec

theorem propagate_cell (hs : s.Nonempty) (B : Form W)
    (test : Local B (family hs p b)) : vanishes B (plane p s) := by
  rw [← top_plane hs p b]
  exact propagate test _

set_option pp.fullNames true in
#print axioms separates_face
set_option pp.fullNames true in
#print axioms facets
set_option pp.fullNames true in
#print axioms top_plane
set_option pp.fullNames true in
#print axioms propagate_cell
end WinterCells
end
end
