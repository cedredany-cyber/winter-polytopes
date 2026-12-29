module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Group14
public import Formal.Group11
public import Formal.Group13
public import Formal.Group12
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Formal.Group09
public import Formal.Group10

@[expose] public section

/- Source file Formal/Lean/WinterLifted.lean -/
section

open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner
open scoped RealInnerProductSpace
noncomputable section
namespace WinterVariation
set_option maxHeartbeats 650000
variable {V W E : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {α : V → ℝ} {r : ℝ → V → W} {b : ℝ → V → ℝ}

/-- Two families in perpendicular coordinate blocks. -/
structure Blocks (P Q : V → W) where
  proj : W →ₗ[ℝ] W
  left : ∀ i, proj (P i) = P i
  right : ∀ i, proj (Q i) = 0
  orth : ∀ i j, ⟪P i,Q j⟫ = 0

def lift (P Q : V → W) (s : ℝ) (i : V) :=
  Real.sqrt (1-s) • P i + Real.sqrt s • Q i
def lVel (s : ℝ) := -1 / (2 * Real.sqrt (1-s))
def rVel (s : ℝ) := 1 / (2 * Real.sqrt s)
def vel (P Q : V → W) (s : ℝ) (i : V) := lVel s • P i + rVel s • Q i

variable {P Q : V → W} {s : ℝ}
omit [Fintype V] [Nonempty V] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem lift_dr (P Q : V → W) (hs : s ∈ I) (i : V) :
    HasDerivAt (fun t => lift P Q t i) (vel P Q s i) s := by
  have a := (((hasDerivAt_id' s).const_sub (1:ℝ)).sqrt (sub_pos.mpr hs.2).ne').smul_const (P i)
  have g := ((hasDerivAt_id' s).sqrt hs.1.ne').smul_const (Q i)
  exact a.add g

omit [Fintype V] [Nonempty V] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem lift_dv (P Q : V → W) (hs : s ∈ I) (i : V) :
    DifferentiableAt ℝ (fun t => vel P Q t i) s := by
  have a : 0 < 1-s := sub_pos.mpr hs.2
  have b : 0 < s := hs.1
  have l : DifferentiableAt ℝ lVel s :=
    by unfold lVel; fun_prop (disch := positivity)
  have r : DifferentiableAt ℝ rVel s :=
    by unfold rVel; fun_prop (disch := positivity)
  exact (l.smul_const (P i)).add (r.smul_const (Q i))

omit [Fintype V] [Nonempty V] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem lift_d (u : Blocks P Q) (hs : s ∈ Icc (0:ℝ) 1) (i j : V) :
    d (lift P Q) s i j = (1-s)*‖P i-P j‖^2+s*‖Q i-Q j‖^2 := by
  have orth : ⟪P i - P j,Q i-Q j⟫ = 0 := by
    simp [inner_sub_left,inner_sub_right,u.orth]
  unfold d lift
  rw [add_sub_add_comm,←smul_sub,←smul_sub,norm_add_sq_real,
    real_inner_smul_left,real_inner_smul_right,orth,norm_smul,norm_smul,
    mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
    Real.sq_sqrt (sub_nonneg.mpr hs.2),Real.sq_sqrt hs.1]
  ring

def velocityMap (u : Blocks P Q) (s : ℝ) : W →ₗ[ℝ] W :=
  (lVel s / Real.sqrt (1-s)) • u.proj +
    (rVel s / Real.sqrt s) • (LinearMap.id - u.proj)

omit [Fintype V] [Nonempty V] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem apply_velocity (u : Blocks P Q) (hs : s ∈ I) (i : V) :
    velocityMap u s (lift P Q s i) = vel P Q s i := by
  have l := (Real.sqrt_pos.mpr (sub_pos.mpr hs.2)).ne'
  have d := (Real.sqrt_pos.mpr hs.1).ne'
  simp only [velocityMap,lift,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    LinearMap.id_apply,map_add,map_smul,u.left,u.right,smul_zero,add_zero,sub_self,zero_add,sub_zero,
    smul_smul,mul_div_cancel₀ _ l,mul_div_cancel₀ _ d,vel]

def path (u : Blocks P Q) (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (inj : ∀ i j, P i = P j → Q i = Q j → i = j)
    (opt : ∀ t ∈ I, ∀ c, cost α (lift P Q t) (b t) ≤ cost α (lift P Q t) c) :
    Path α (lift P Q) b where
  pos := ha
  unit := hs
  cont := by unfold lift; fun_prop
  distinct := by
    intro t ht i j e
    have a := congrArg u.proj e
    simp only [lift,map_add,map_smul,u.left,u.right,smul_zero,add_zero] at a
    have l := (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne'
    have g := (Real.sqrt_pos.mpr ht.1).ne'
    have pq := smul_right_injective W l a
    unfold lift at e
    rw [pq] at e
    exact inj i j pq (smul_right_injective W g (add_left_cancel e))
  best := opt
  vel := vel P Q
  acc := fun t i => deriv (fun s => vel P Q s i) t
  dr := fun _ h => lift_dr P Q h
  dv := fun _ h i => (lift_dv P Q h i).hasDerivAt
  chord := by
    intro t ht i j
    have e := lift_d u (Ioo_subset_Icc_self ht) i j
    simpa [d,lift] using e

theorem path_exists (u : Blocks P Q) (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (inj : ∀ i j, P i = P j → Q i = Q j → i = j) :
    ∃ b, ∃ p : Path α (lift P Q) b, p.vel = vel P Q := by
  choose b opt using fun t => minimum ha hs (lift P Q t)
  exact ⟨b,path u ha hs inj (b:=b) (fun t _ => opt t),rfl⟩

#print axioms lift_dr
#print axioms lift_dv
#print axioms lift_d
#print axioms apply_velocity
#print axioms path_exists
end WinterVariation
end
end

/- Source file Formal/Lean/WinterDirect.lean -/
section

open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner
open scoped RealInnerProductSpace
noncomputable section
namespace WinterVariation
set_option maxHeartbeats 650000
variable {V W E : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {α : V → ℝ} {r : ℝ → V → W} {b : ℝ → V → ℝ}

variable {P Q : V → W} {s : ℝ} {Y : Type} [MeasurableSpace Y]
variable {p : Path α (lift P Q) b}

structure LocalData (p : Path α (lift P Q) b) (s : ℝ) (Y : Type) [MeasurableSpace Y] where
  c : Chart p s Y
  cover : WinterCells.Covered (lift P Q s) (b s) (src c.z) (dst c.z)
  flux : (∀ a, d (lift P Q) 1 (src c.z a) (dst c.z a) = d (lift P Q) 0 (src c.z a) (dst c.z a)) →
    WinterCells.FluxTest (lift P Q s) (p.vel s) (b s) (energy c.z - jump c.z)

def junction (u : Blocks P Q) (eq : p.vel = vel P Q) (hs : s ∈ I) (l : LocalData p s Y) :
    Junction l.c := by
  classical
  have act : WinterCells.Live Finset.univ (lift P Q s) (b s) := by
    refine WinterCells.live_of_strict fun i => ?_
    have a := masses (p.distinct s hs) (p.best s hs)
    obtain ⟨x,hx⟩ := strict_point (r:=lift P Q s) (b:=b s) (p.distinct s hs) i
      (by rw [a];exact p.pos i)
    exact ⟨x,fun j h => hx j h.symm⟩
  let L := velocityMap u s
  have mv (i j) : L (lift P Q s i - lift P Q s j) = p.vel s i - p.vel s j := by
    rw [eq,map_sub,apply_velocity u hs,apply_velocity u hs]
  refine ⟨L,mv,l.cover,fun flat =>
    WinterCells.corner_of_flux act l.cover ?_ ?_ (l.flux flat)⟩
  · intro i j k
    change ⟪L _,_⟫ + ⟪L _,_⟫ = _
    rw [mv,mv]
  · intro a
    change ⟪L _,_⟫ + ⟪L _,_⟫ = _
    rw [mv,real_inner_comm,←two_mul,moving_chord p hs]
    unfold rate
    rw [flat,sub_self]

omit [Fintype V] [Nonempty V] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem test_endpoints (P Q : V → W) :
    d (lift P Q) 0 = (fun i j => ‖P i - P j‖^2) ∧
    d (lift P Q) 1 = (fun i j => ‖Q i - Q j‖^2) := by
  constructor <;> funext i j <;> simp [d,lift]

theorem on_segment (u : Blocks P Q) (eq : p.vel = vel P Q)
    (all : ∀ s ∈ I, Nonempty (LocalData p s Y))
    (ne : (fun i j => ‖P i-P j‖^2) ≠ (fun i j => ‖Q i-Q j‖^2)) :
    StrictConcaveOn ℝ (Icc 0 1) (fun s => value α (lift P Q s)) := by
  apply strict_gaussian (p:=p) (Y:=Y)
  · intro t ht
    obtain ⟨l⟩ := all t ht
    exact ⟨l.c,⟨junction u eq ht l⟩⟩
  · rw [(test_endpoints P Q).1,(test_endpoints P Q).2]
    exact ne

/-- Starting from the two lists of vectors in perpendicular coordinate blocks.
Optimum selection, the lifted curve, its derivatives and all the geometry of
the winner faces are produced internally. The remaining analytic obligations
are explicit in the last argument. -/
theorem strict_lift (u : Blocks P Q) (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (inj : ∀ i j, P i = P j → Q i = Q j → i = j)
    (ne : (fun i j => ‖P i-P j‖^2) ≠ (fun i j => ‖Q i-Q j‖^2))
    (regular : ∀ b (p : Path α (lift P Q) b), p.vel = vel P Q →
      ∀ s ∈ I, Nonempty (LocalData p s Y)) :
    StrictConcaveOn ℝ (Icc 0 1) (fun s => value α (lift P Q s)) := by
  obtain ⟨b,p,e⟩ := path_exists u ha hs inj
  exact on_segment u e (regular b p e) ne

/-- For distinct distance tables a nonpositive initial slope forces strict
loss. Only a genuine one-sided limit at zero is needed. -/
theorem recover (u : Blocks P Q) (eq : p.vel = vel P Q)
    (all : ∀ s ∈ I, Nonempty (LocalData p s Y))
    {a : ℝ} (init : Tendsto (slope p) (𝓝[>] 0) (𝓝 a)) (sign : a ≤ 0)
    (best : value α P ≤ value α Q) :
    ∀ i j, ‖P i-P j‖^2 = ‖Q i-Q j‖^2 := by
  classical
  by_contra fail
  have ne : d (lift P Q) 0 ≠ d (lift P Q) 1 := by
    rw [(test_endpoints P Q).1,(test_endpoints P Q).2]
    exact fun e => fail (fun i j => congrFun (congrFun e i) j)
  have ch : ∀ s ∈ I, Nonempty (Chart p s Y) := fun s hs => ⟨(all s hs).some.c⟩
  let F := obj α (lift P Q)
  have co : ContinuousOn F (Icc 0 1) := (value_cont p.pos p.unit).comp_continuousOn p.cont
  have d1 : ∀ s ∈ I, HasDerivAt F (slope p s) s :=
    fun s hs => first (ch s hs).some.z hs
  obtain ⟨t,ht,at_t⟩ := exists_hasDerivAt_eq_slope F (slope p) zero_lt_one co d1
  have nonneg : 0 ≤ slope p t := by
    have e₀ : lift P Q 0 = P := by funext i;simp [lift]
    have e₁ : lift P Q 1 = Q := by funext i;simp [lift]
    unfold F obj at at_t
    rw [sub_zero,div_one,e₀,e₁] at at_t
    exact at_t.symm ▸ sub_nonneg.mpr best
  have down : StrictAntiOn (slope p) I := by
    intro x hx y hy lt
    let l (s : ℝ) (hs : s ∈ I) := (all s hs).some
    have deriv2 (s : ℝ) (hs : s ∈ I) :
        HasDerivAt (slope p) (deriv (deriv F) s) s := by
      unfold F
      rw [real_second ch (l s hs).c hs]
      exact second (l s hs).c.z hs
    have sub : Icc x y ⊆ I := fun z hz => ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩
    obtain ⟨s,h,sec⟩ := exists_hasDerivAt_eq_slope (slope p) (deriv (deriv F)) lt
      (fun z hz => (deriv2 z (sub hz)).continuousAt.continuousWithinAt)
      (fun z hz => deriv2 z (sub (Ioo_subset_Icc_self hz)))
    have hh := sub (Ioo_subset_Icc_self h)
    have neg := curvature ch (l s hh).c (junction u eq hh (l s hh)) hh ne
    change deriv (deriv F) s < 0 at neg
    rw [sec] at neg
    exact lt_of_not_ge fun le => (not_lt_of_ge (div_nonneg (sub_nonneg.mpr le) (sub_pos.mpr lt).le)) neg
  obtain ⟨v,vp,vt⟩ := exists_between ht.1
  have hv : v ∈ I := ⟨vp,vt.trans ht.2⟩
  have low : slope p v ≤ a := by
    apply ge_of_tendsto init
    filter_upwards [Ioo_mem_nhdsGT vp] with x hx
    exact (down ⟨hx.1,hx.2.trans hv.2⟩ hv hx.2).le
  exact (not_lt_of_ge (low.trans (sign.trans nonneg))) (down hv ht vt)

#print axioms junction
#print axioms test_endpoints
#print axioms on_segment
#print axioms strict_lift
#print axioms recover
end WinterVariation
end
end

/- Source file Formal/Lean/WinterFromVolume.lean -/
section
open Set MeasureTheory Filter Topology WinterCells WinterRadial WinterBump WinterWinner
open scoped RealInnerProductSpace
noncomputable section
namespace WinterVariation
set_option maxHeartbeats 1300000
variable {W V Y : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]
  [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace Y]
  {α : V → ℝ} {r : ℝ → V → W} {b : ℝ → V → ℝ}
  {s : ℝ} {p : Path α r b}

/-- Conditions on the Gaussian area formula, indexing, and regularized
volume estimates. No balance, test on a junction, or face coverage in this input. -/
structure Physical (c : Chart p s Y) where
  μ : V → V → Measure W
  C : ℝ
  surface : Area (r s) (b s) (fun x => C * Real.exp (-(‖x‖^2)/2)) μ
  sym : ∀ i j, μ i j = μ j i
  listed : WinterStar.Edges c.z.e c.z.f
  meas : ∀ a, c.z.μ a = μ (c.z.e a) (c.z.f a)
  bd : ∀ a, ∃ M, ∀ x, ‖fderiv ℝ (c.data.S a) x‖ ≤ M
  bulk : ∀ i z ε, 0 < ε →
    WinterBounds.Volume c.data (WinterStar.direction c.z.e c.z.f i (bump z ε))

variable {c : Chart p s Y}

theorem polar_eq (u : Physical c) (zero : energy c.z - jump c.z = 0) :
    Equation (r s) (p.vel s) c.z.db u.μ := by
  intro i x ε he
  have ha (a : Fin c.n) (y : W) :
      h c.z a y = ⟪p.vel s (c.z.e a)-p.vel s (c.z.f a),y⟫ +
        (c.z.db (c.z.e a)-c.z.db (c.z.f a)) := rfl
  have hi := WinterStar.jump_integrable c.data (fun a => WinterPolar.affine_c1 (ha a))
  have ok := WinterBounds.compact (WinterBump.smooth x he) (WinterBump.compact x he)
  exact WinterStar.identity (r:=r s) (w:=p.vel s) (b:=c.z.db)
    u.listed u.sym u.meas c.data u.bd ha hi (center c.z)
    (sub_eq_zero.mp zero) i ok (u.bulk i x ε he)

theorem flux_from_volume (u : Physical c) (hs : s ∈ I) :
    FluxTest (r s) (p.vel s) (b s) (energy c.z - jump c.z) := by
  have live : WinterCells.Live Finset.univ (r s) (b s) := by
    refine live_of_strict fun i => ?_
    have a := masses (p.distinct s hs) (p.best s hs)
    obtain ⟨x,hx⟩ := strict_point (r:=r s) (b:=b s) (p.distinct s hs) i
      (by rw [a];exact p.pos i)
    exact ⟨x,fun j h => hx j h.symm⟩
  exact flux_test live u.surface (sub_nonneg.mpr (jump_bound c)) (polar_eq u)

#print axioms polar_eq
#print axioms flux_from_volume
end WinterVariation
end
end

/- Source file Formal/Lean/WinterCovered.lean -/
section

/-!
Relative openness of a strict two-winner locus and positivity of its
surface integral. A chart may be based at any point of the tie plane.
The density need only be positive on the patch and integrable there.
-/

open Filter Topology MeasureTheory Set Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCells
set_option maxHeartbeats 850000

variable {V W : Type} [Fintype V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {r : V → W} {b : V → ℝ} {i j : V} {x : W}

theorem openness (h : strictPair r b i j x) :
    ∃ δ > 0, ∀ z : W, ‖z‖ < δ → ⟪r j-r i,z⟫ = 0 → strictPair r b i j (x+z) := by
  let G (l : V) (z : W) := ⟪r l,x+z⟫ + b l
  have cz (l) : Tendsto (G l) (𝓝 0) (𝓝 (⟪r l,x⟫ + b l)) := by
    have hc : Continuous (G l) :=
      (continuous_const.inner (continuous_const.add continuous_id)).add continuous_const
    simpa [G] using (hc.continuousAt (x := 0)).tendsto
  have near : ∀ᶠ z in 𝓝 (0 : W), ∀ l, l ≠ i → l ≠ j → G l z < G i z := by
    apply eventually_all.mpr
    intro l
    by_cases li : l = i
    · exact Eventually.of_forall (fun _ n => (n li).elim)
    by_cases lj : l = j
    · exact Eventually.of_forall (fun _ _ n => (n lj).elim)
    exact ((cz l).eventually_lt (cz i) (h.2 l li lj)).mono (fun _ e _ _ => e)
  obtain ⟨δ,p,m⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨δ,p,fun z hz orth => ⟨?_,m (y:=z) (by simpa using hz)⟩⟩
  rw [inner_sub_left,sub_eq_zero] at orth
  rw [inner_add_right,inner_add_right,orth]
  linarith [h.1]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- Pull the density back to coordinates centered at p. -/
def patchDensity (r : V → W) (b : V → ℝ) (i j : V) (p : W)
    (A : H →ₗᵢ[ℝ] W) (ρ : W → ℝ) : H → ℝ :=
  {u : H | strictPair r b i j (p+A u)}.indicator (fun u => ρ (p+A u))

theorem patch_pos_at (A : H →ₗᵢ[ℝ] W) (orth : ∀ u, ⟪r j-r i,A u⟫ = 0)
    {p : W} {y : H} (h : strictPair r b i j (p+A y))
    {ρ : W → ℝ} (pos : ∀ z, 0 < ρ z)
    (int : Integrable (patchDensity r b i j p A ρ) volume) :
    0 < ∫ u, patchDensity r b i j p A ρ u := by
  obtain ⟨δ,d,near⟩ := openness h
  have nn : 0 ≤ patchDensity r b i j p A ρ := by
    intro u
    exact indicator_nonneg (fun _ _ => (pos _).le) _
  apply (integral_pos_iff_support_of_nonneg nn int).mpr
  have sub : Metric.ball y δ ⊆ Function.support (patchDensity r b i j p A ρ) := by
    intro u hu
    rw [Metric.mem_ball,dist_eq_norm] at hu
    have e : strictPair r b i j (p+A u) := by
      have l := near (A (u-y)) (by rwa [A.norm_map]) (orth _)
      rwa [map_sub,add_assoc,add_sub_cancel] at l
    rw [Function.mem_support,patchDensity,indicator_of_mem
      (show u ∈ {z : H | strictPair r b i j (p+A z)} from e)]
    exact (pos _).ne'
  exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr d)).trans_le
    (measure_mono sub)

theorem patch_pos (h : strictPair r b i j x) (A : H →ₗᵢ[ℝ] W)
    (orth : ∀ u, ⟪r j-r i,A u⟫ = 0) {ρ : W → ℝ} (pos : ∀ z, 0 < ρ z)
    (int : Integrable (fun u => {y : H | strictPair r b i j (x+A y)}.indicator
      (fun y => ρ (x+A y)) u) volume) :
    0 < ∫ u, {y : H | strictPair r b i j (x+A y)}.indicator
      (fun y => ρ (x+A y)) u := by
  exact patch_pos_at A orth (p:=x) (y:=0) (by simpa using h) pos int

set_option pp.fullNames true in
#print axioms WinterCells.openness
set_option pp.fullNames true in
#print axioms WinterCells.patch_pos_at
set_option pp.fullNames true in
#print axioms WinterCells.patch_pos

/-- For a fixed chart on the tie plane, a positive normalized integral
is equivalent to the existence of a strict two-way tie. The base point
p need not be a winner. -/
theorem patch_pos_iff (A : H →ₗᵢ[ℝ] W) {p : W} {ρ : W → ℝ}
    (ne : r j ≠ r i) (pos : ∀ z, 0 < ρ z)
    (tie : ⟪r i,p⟫ + b i = ⟪r j,p⟫ + b j)
    (ran : ∀ z : W, (∃ u, A u = z) ↔ ⟪r j-r i,z⟫ = 0)
    (int : Integrable (patchDensity r b i j p A ρ) volume) :
    0 < (∫ u, patchDensity r b i j p A ρ u) / ‖r j-r i‖ ↔ ∃ x, strictPair r b i j x := by
  constructor
  · intro hp
    by_contra bad
    have zero : ∀ u, patchDensity r b i j p A ρ u = 0 := by
      intro u
      apply indicator_of_notMem
      exact fun h => bad ⟨_,h⟩
    simp [zero] at hp
  · rintro ⟨x,h⟩
    have normal : ⟪r j-r i,x-p⟫ = 0 := by
      rw [inner_sub_left,inner_sub_right,inner_sub_right]
      linarith [h.1]
    obtain ⟨y,hy⟩ := (ran (x-p)).mpr normal
    have won : strictPair r b i j (p + A y) := by rwa [hy,add_sub_cancel]
    exact div_pos (patch_pos_at A (fun u => (ran _).mp ⟨u,rfl⟩) won pos int)
      (norm_pos_iff.mpr (sub_ne_zero.mpr ne))

variable {E : Type}

/-- An enumeration of positive weights covers every exposed pair. Only
one chart per tie plane is required and either edge ordering is allowed. -/
theorem covered_of_weights (r : V → W) (b : V → ℝ) (ρ : W → ℝ)
    (weight : V → V → ℝ) (e f : E → V)
    (inj : Function.Injective r) (pos : ∀ z, 0 < ρ z)
    (formula : ∀ i j, i ≠ j → ∃ (p : W) (A : H →ₗᵢ[ℝ] W),
      ⟪r i,p⟫ + b i = ⟪r j,p⟫ + b j ∧
      (∀ z : W, (∃ u, A u = z) ↔ ⟪r j-r i,z⟫ = 0) ∧
      Integrable (patchDensity r b i j p A ρ) volume ∧
      weight i j = (∫ u, patchDensity r b i j p A ρ u) / ‖r j-r i‖)
    (listed : ∀ i j, i ≠ j → 0 < weight i j →
       ∃ a, (e a = i ∧ f a = j) ∨ (e a = j ∧ f a = i)) :
    Covered r b e f := by
  intro i j ij h
  obtain ⟨p,A,tie,ran,int,eq⟩ := formula i j ij
  apply listed i j ij
  rw [eq]
  exact (patch_pos_iff A (inj.ne ij.symm) pos tie ran int).mpr h

set_option pp.fullNames true in
#print axioms WinterCells.patch_pos_iff
set_option pp.fullNames true in
#print axioms WinterCells.covered_of_weights
end WinterCells
end
end

/- Source file Formal/Lean/WinterGaussianPatch.lean -/
section

/-!
For a positive constant times the Gaussian density, the integrability
hypothesis in the surface-weight criterion follows from a chart estimate.
No orthogonality of the chart base point is required.
-/
open MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCells
set_option maxHeartbeats 80000

variable {V W H : Type} [Fintype V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

omit [FiniteDimensional ℝ H] in
theorem patch_measurable (r : V → W) (b : V → ℝ) (i j : V) (p : W) (A : H →ₗᵢ[ℝ] W) :
    MeasurableSet {u : H | strictPair r b i j (p+A u)} := by
  let G (l : V) (u : H) := ⟪r l,p+A u⟫ + b l
  have g (l) : Measurable (G l) := by
    have hc : Continuous (G l) :=
      (continuous_const.inner (continuous_const.add A.continuous)).add continuous_const
    exact hc.measurable
  change MeasurableSet ({u | G i u = G j u} ∩
    {u | ∀ l, l ≠ i → l ≠ j → G l u < G i u})
  apply (measurableSet_eq_fun (g i) (g j)).inter
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro l
  by_cases a : l = i
  · simp [a]
  by_cases d : l = j
  · simp [d]
  simp only [ne_eq,a,d,not_false_eq_true,true_implies]
  exact
    (measurableSet_lt (g l) (g i) : MeasurableSet {u | G l u < G i u})

omit [Fintype V] in
theorem chart_exp_integrable (p : W) (A : H →ₗᵢ[ℝ] W) :
    Integrable (fun u => Real.exp (-(‖p+A u‖^2)/2)) volume := by
  have base : Integrable (fun u : H => Real.exp (-(1/4:ℝ) * ‖u‖^2)) volume := by
    have q := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := ((1/4:ℝ) : ℂ)) (by rw [Complex.ofReal_re]; norm_num) 0 (0:H)).norm
    simpa only [zero_mul,add_zero,Complex.norm_exp,←Complex.ofReal_neg,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re] using q
  apply (base.const_mul (Real.exp (‖p‖^2/2))).mono'
  · exact (show Continuous (fun u => Real.exp (-(‖p+A u‖^2)/2)) by fun_prop).aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_add,Real.exp_le_exp]
  have h : ‖u‖ ≤ ‖p+A u‖ + ‖p‖ := by
    simpa [add_sub_cancel_left] using (norm_sub_le (p+A u) p)
  nlinarith [sq_nonneg (‖p+A u‖ - ‖p‖),
    pow_le_pow_left₀ (norm_nonneg u) h 2]

theorem gaussian_patch_integrable (r : V → W) (b : V → ℝ) (i j : V)
    (p : W) (A : H →ₗᵢ[ℝ] W) (C : ℝ) :
    Integrable (patchDensity r b i j p A (fun x => C * Real.exp (-(‖x‖^2)/2))) volume :=
  ((chart_exp_integrable p A).const_mul C).indicator (patch_measurable r b i j p A)

set_option pp.fullNames true in
#print axioms WinterCells.patch_measurable
set_option pp.fullNames true in
#print axioms WinterCells.gaussian_patch_integrable

theorem covered_gaussian {E : Type} (r : V → W) (b : V → ℝ) (C : ℝ)
    (weight : V → V → ℝ) (e f : E → V)
    (inj : Function.Injective r) (pos : 0 < C)
    (formula : ∀ i j, i ≠ j → ∃ (p : W) (A : H →ₗᵢ[ℝ] W),
      ⟪r i,p⟫ + b i = ⟪r j,p⟫ + b j ∧
      (∀ z : W, (∃ u, A u = z) ↔ ⟪r j-r i,z⟫ = 0) ∧
      weight i j =
        (∫ u, patchDensity r b i j p A (fun x => C * Real.exp (-(‖x‖^2)/2)) u) / ‖r j-r i‖)
    (listed : ∀ i j, i ≠ j → 0 < weight i j →
       ∃ a, (e a = i ∧ f a = j) ∨ (e a = j ∧ f a = i)) :
    Covered r b e f := by
  refine covered_of_weights (H:=H) r b (fun x => C * Real.exp (-(‖x‖^2)/2))
    weight e f inj (fun _ => mul_pos pos (Real.exp_pos _)) ?_ listed
  intro i j ij
  obtain ⟨p,A,tie,ran,eq⟩ := formula i j ij
  exact ⟨p,A,tie,ran,gaussian_patch_integrable r b i j p A C,eq⟩

set_option pp.fullNames true in
#print axioms WinterCells.covered_gaussian
end WinterCells

end
end

/- Source file Formal/Lean/WinterAreaPos.lean -/
section

open Set MeasureTheory WinterCells Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace WinterRadial
set_option maxHeartbeats 850000
variable {W V : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]

/- A chart also exists for a zero-dimensional interface. A specified
unit vector in the plane would preclude that case. -/
omit [MeasurableSpace W] [BorelSpace W] in
theorem area_chart {u : W} (hu : u ≠ 0) :
    ∃ A : Plane W →ₗᵢ[ℝ] W, ∀ x : W, (∃ y, A y = x) ↔ ⟪u,x⟫ = 0 := by
  let S := (ℝ ∙ u)ᗮ
  have dim : Module.finrank ℝ S = Module.finrank ℝ W - 1 := by
    have e := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu] at e
    rw [← e,Nat.add_sub_cancel_left]
  let B := ((stdOrthonormalBasis ℝ S).reindex (finCongr dim)).repr
  refine ⟨S.subtypeₗᵢ.comp B.symm.toLinearIsometry,?_⟩
  intro x
  constructor
  · rintro ⟨y,rfl⟩
    exact mem_orthogonal_singleton_iff_inner_right.mp (B.symm y).property
  · intro hx
    let z : S := ⟨x,mem_orthogonal_singleton_iff_inner_right.mpr hx⟩
    refine ⟨B z,?_⟩
    change ((B.symm (B z) : S) : W) = x
    rw [B.symm_apply_apply]

variable [Fintype V] {r : V → W} {b : V → ℝ} {μ : V → V → Measure W}

omit [BorelSpace W] in
theorem area_pos {i j : V} {x : W} {C : ℝ}
    (surf : Area r b (fun x => C * Real.exp (-(‖x‖^2)/2)) μ)
    (fin : IsFiniteMeasure (μ i j)) (ne : r j-r i ≠ 0) (ij : i ≠ j)
    (h : strictPair r b i j x) : 0 < (μ i j).real Set.univ := by
  let _ : IsFiniteMeasure (μ i j) := fin
  obtain ⟨A,ran⟩ := area_chart ne
  have chart := surf.chart i j ij x h.1 A ran (fun _ => 1) continuous_const
  have pos := patch_pos h A (fun u => (ran _).mp ⟨u,rfl⟩) surf.pos
    (gaussian_patch_integrable r b i j x A C)
  rw [integral_indicator (patch_measurable r b i j x A)] at pos
  simp only [one_mul,integral_const,smul_eq_mul,mul_one] at chart
  rw [chart]
  exact div_pos pos (norm_pos_iff.mpr ne)

set_option pp.fullNames true in
#print axioms WinterRadial.area_chart
set_option pp.fullNames true in
#print axioms WinterRadial.area_pos
end WinterRadial


end
end

/- Source file Formal/Lean/WinterJunction.lean -/
section
open Set MeasureTheory Filter Topology WinterCells WinterRadial
open scoped RealInnerProductSpace
noncomputable section
namespace WinterVariation
set_option maxHeartbeats 1300000
variable {W V Y : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]
  [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace Y]
  {α : V → ℝ} {r : ℝ → V → W} {b : ℝ → V → ℝ}
  {s : ℝ} {p : Path α r b} {c : Chart p s Y}

omit [BorelSpace W] in
theorem coverage (u : Physical c) (hs : s ∈ I) :
    Covered (r s) (b s) (src c.z) (dst c.z) := by
  intro i j ij hx
  obtain ⟨x,hx⟩ := hx
  have ne : r s j-r s i ≠ 0 := sub_ne_zero.mpr ((p.distinct s hs).ne ij.symm)
  obtain ⟨a,ha,_⟩ := u.listed.once i j ij
  have ma : c.z.μ a = u.μ i j := by
    rw [u.meas]
    rcases ha with h|h
    · rw [h.1,h.2]
    · rw [h.1,h.2,u.sym]
  have fin : IsFiniteMeasure (u.μ i j) := by rw [←ma]; exact (c.data.A a).fin
  have hit : 0 < (c.z.μ a).real univ := by
    rw [ma]
    exact area_pos (x:=x) u.surface fin ne ij hx
  exact ⟨⟨a,hit⟩,ha⟩

variable {P Q : V → W} {l : Path α (lift P Q) b}

def local_of_volume {c : Chart l s Y} (u : Physical c) (hs : s ∈ I) : LocalData l s Y :=
  ⟨c,coverage u hs,fun _ => flux_from_volume u hs⟩

/-- Only bulk and area data are required in addition to Chart.
There is no junction, sector, or coverage hypothesis. -/
theorem strict_physical (u : Blocks P Q) (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (inj : ∀ i j, P i = P j → Q i = Q j → i = j)
    (ne : (fun i j => ‖P i-P j‖^2) ≠ (fun i j => ‖Q i-Q j‖^2))
    (regular : ∀ b (p : Path α (lift P Q) b), p.vel = vel P Q →
      ∀ s ∈ I, ∃ c : Chart p s Y, Nonempty (Physical c)) :
    StrictConcaveOn ℝ (Icc 0 1) (fun s => WinterWinner.value α (lift P Q s)) := by
  apply strict_lift (Y:=Y) u ha hs inj ne
  intro b p ep t ht
  obtain ⟨c,⟨a⟩⟩ := regular b p ep t ht
  exact ⟨local_of_volume a ht⟩

theorem recover_physical (u : Blocks P Q) (eq : l.vel = vel P Q)
    (all : ∀ s ∈ I, ∃ c : Chart l s Y, Nonempty (Physical c))
    {a : ℝ} (init : Tendsto (slope l) (𝓝[>] 0) (𝓝 a)) (sign : a ≤ 0)
    (best : WinterWinner.value α P ≤ WinterWinner.value α Q) :
    ∀ i j, ‖P i-P j‖^2 = ‖Q i-Q j‖^2 := by
  refine recover (Y:=Y) u eq ?_ init sign best
  intro t ht
  obtain ⟨c,⟨a⟩⟩ := all t ht
  exact ⟨local_of_volume a ht⟩

#print axioms coverage
#print axioms local_of_volume
#print axioms strict_physical
#print axioms recover_physical
end WinterVariation
end
end

/- Source file Formal/Lean/WinterPlaneChange.lean -/
section

/-!
Volume on an affine hyperplane is independent of the anchor and of
the choice of an orthonormal chart. The transition map is a translation
after a linear isometric equivalence of the parameter space.
-/

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace WinterRadial
set_option maxHeartbeats 650000

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {u : W}

theorem chart_transition (A B : Plane W →ₗᵢ[ℝ] W)
    (ha : ∀ x, (∃ y, A y = x) ↔ ⟪u,x⟫ = 0)
    (hb : ∀ x, (∃ y, B y = x) ↔ ⟪u,x⟫ = 0)
    (c d : W) (he : ⟪u,c-d⟫ = 0) :
    ∃ (T : Plane W ≃ₗᵢ[ℝ] Plane W) (a : Plane W), ∀ y, c + A y = d + B (a + T y) := by
  have eq : LinearMap.range A.toLinearMap = LinearMap.range B.toLinearMap := by
    ext x
    exact (ha x).trans (hb x).symm
  let R := LinearIsometryEquiv.ofEq _ _ eq
  let T := A.equivRange.trans (R.trans B.equivRange.symm)
  have change (y : Plane W) : B (T y) = A y := by
    let z := R (A.equivRange y)
    exact congrArg Subtype.val (B.equivRange.apply_symm_apply z)
  obtain ⟨a,h⟩ := (hb _).mpr he
  refine ⟨T,a,fun y => ?_⟩
  rw [map_add,change,h,← add_assoc,add_sub_cancel]

theorem plane_change (A B : Plane W →ₗᵢ[ℝ] W)
    (ha : ∀ x, (∃ y, A y = x) ↔ ⟪u,x⟫ = 0)
    (hb : ∀ x, (∃ y, B y = x) ↔ ⟪u,x⟫ = 0)
    (c d : W) (he : ⟪u,c-d⟫ = 0) (f : W → ℝ) :
    (∫ y, f (c+A y)) = ∫ y, f (d+B y) := by
  obtain ⟨T,a,h⟩ := chart_transition A B ha hb c d he
  calc
    (∫ y, f (c+A y)) = ∫ y, f (d+B (a+T y)) := by simp_rw [h]
    _ = ∫ y, f (d+B (a+y)) :=
      T.measurePreserving.integral_comp T.toMeasurableEquiv.measurableEmbedding
        (fun y => f (d+B (a+y)))
    _ = ∫ y, f (d+B y) := integral_add_left_eq_self a (f := fun y => f (d+B y))

set_option pp.fullNames true in
#print axioms WinterRadial.chart_transition
set_option pp.fullNames true in
#print axioms WinterRadial.plane_change
end WinterRadial
end
end

/- Source file Formal/Lean/WinterArea.lean -/
section

open Set MeasureTheory WinterCells
open scoped RealInnerProductSpace
noncomputable section
namespace WinterRadial
set_option maxHeartbeats 850000

variable {W V : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] [Fintype V]

/-- A Gaussian sheet measure in a specified orthonormal chart. The restriction
precedes the density and the pushforward, so no mass is assigned to junctions. -/
def chartArea (r : V → W) (b : V → ℝ) (i j : V) (C : ℝ)
    (p : W) (A : Plane W →ₗᵢ[ℝ] W) : Measure W :=
  let φ := fun u => p + A u
  let S := {u | strictPair r b i j (φ u)}
  let D := fun u => C * Real.exp (-(‖φ u‖^2)/2) / ‖r j-r i‖
  ((volume.restrict S).withDensity (fun u => ENNReal.ofReal (D u))).map φ

omit [Fintype V] [BorelSpace W] [FiniteDimensional ℝ W] in
theorem chartArea_finite (r : V → W) (b : V → ℝ) (i j : V) (C : ℝ)
    (p : W) (A : Plane W →ₗᵢ[ℝ] W) : IsFiniteMeasure (chartArea r b i j C p A) := by
  let φ := fun u => p + A u
  let S := {u | strictPair r b i j (φ u)}
  let D := fun u => C * Real.exp (-(‖φ u‖^2)/2) / ‖r j-r i‖
  have hd : Integrable D (volume.restrict S) :=
    (((chart_exp_integrable p A).const_mul C).div_const ‖r j-r i‖).restrict
  have hν : IsFiniteMeasure ((volume.restrict S).withDensity (fun u => ENNReal.ofReal (D u))) :=
    isFiniteMeasure_withDensity hd.lintegral_lt_top.ne
  exact inferInstanceAs (IsFiniteMeasure
    (((volume.restrict S).withDensity (fun u => ENNReal.ofReal (D u))).map φ))

omit [FiniteDimensional ℝ W] in
theorem chartArea_support (r : V → W) (b : V → ℝ) (i j : V) (C : ℝ)
    (p : W) (A : Plane W →ₗᵢ[ℝ] W) :
    ∀ᵐ x ∂chartArea r b i j C p A, strictPair r b i j x := by
  have hm : MeasurableSet {x | strictPair r b i j x} := by
    simpa only [LinearIsometry.id_apply, zero_add] using
      patch_measurable r b i j 0 (LinearIsometry.id : W →ₗᵢ[ℝ] W)
  have hc : Continuous (fun u => p + A u) := continuous_const.add A.continuous
  unfold chartArea
  apply (ae_map_iff hc.measurable.aemeasurable hm).mpr
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (patch_measurable r b i j p A))

omit [Fintype V] [FiniteDimensional ℝ W] in
theorem chartArea_integral (r : V → W) (b : V → ℝ) (i j : V) {C : ℝ} (pos : 0 < C)
    (p : W) (A : Plane W →ₗᵢ[ℝ] W) (f : W → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂chartArea r b i j C p A) =
      (∫ u in {u | strictPair r b i j (p + A u)},
        f (p + A u) * (C * Real.exp (-(‖p + A u‖^2)/2))) / ‖r j-r i‖ := by
  let φ := fun u => p + A u
  let D := fun u => C * Real.exp (-(‖φ u‖^2)/2) / ‖r j-r i‖
  have hc : Continuous φ := continuous_const.add A.continuous
  have hd : Continuous D := by unfold D; fun_prop
  have hp (u) : 0 ≤ D u := div_nonneg
    (mul_nonneg pos.le (Real.exp_pos _).le) (norm_nonneg _)
  unfold chartArea
  dsimp only
  rw [integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  change (ENNReal.ofReal (D u)).toReal • f (φ u) = _
  rw [ENNReal.toReal_ofReal (hp u), smul_eq_mul, mul_comm, ← mul_div_assoc]

omit [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] in
theorem chartArea_change (r : V → W) (b : V → ℝ) (i j : V) {p c : W}
    (hp : ⟪r i,p⟫ + b i = ⟪r j,p⟫ + b j)
    (hc : ⟪r i,c⟫ + b i = ⟪r j,c⟫ + b j)
    (A B : Plane W →ₗᵢ[ℝ] W)
    (ha : ∀ x, (∃ y, A y = x) ↔ ⟪r j-r i,x⟫ = 0)
    (hb : ∀ x, (∃ y, B y = x) ↔ ⟪r j-r i,x⟫ = 0)
    (f : W → ℝ) :
    (∫ u in {u | strictPair r b i j (p + A u)}, f (p + A u)) =
      ∫ u in {u | strictPair r b i j (c + B u)}, f (c + B u) := by
  have he : ⟪r j-r i,p-c⟫ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  let S := {x | strictPair r b i j x}
  have HH := plane_change A B ha hb p c he (S.indicator f)
  rw [← integral_indicator (patch_measurable r b i j p A),
    ← integral_indicator (patch_measurable r b i j c B)]
  have heq (z : W) (D : Plane W →ₗᵢ[ℝ] W) :
      {u | strictPair r b i j (z + D u)}.indicator (fun u => f (z + D u)) =
        fun u => S.indicator f (z + D u) :=
    funext fun _ => indicator_comp_right (s := S) (g := f) (fun u => z + D u)
  rw [heq p A, heq c B]
  exact HH

set_option pp.fullNames true in
#print axioms WinterRadial.chartArea_finite
set_option pp.fullNames true in
#print axioms WinterRadial.chartArea_support
set_option pp.fullNames true in
#print axioms WinterRadial.chartArea_integral
set_option pp.fullNames true in
#print axioms WinterRadial.chartArea_change


/-- The formula extends to measurable tests. In particular indicator functions
can be used to identify measures, even if opposite orientations are built with
different base points and orthonormal frames. -/
structure AreaPiece (r : V → W) (b : V → ℝ) (i j : V) (C : ℝ) (μ : Measure W) : Prop where
  support : ∀ᵐ x ∂μ, strictPair r b i j x
  chart : ∀ c, ⟪r i,c⟫ + b i = ⟪r j,c⟫ + b j →
    ∀ A : Plane W →ₗᵢ[ℝ] W, (∀ x, (∃ y, A y = x) ↔ ⟪r j-r i,x⟫ = 0) →
    ∀ f : W → ℝ, Measurable f →
      (∫ x, f x ∂μ) =
        (∫ u in {u | strictPair r b i j (c + A u)},
          f (c+A u) * (C * Real.exp (-(‖c+A u‖^2)/2))) / ‖r j-r i‖

omit [Fintype V] [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] in
theorem sheet_point (r : V → W) (b : V → ℝ) (i j : V) (hne : r j-r i ≠ 0) :
    ∃ p, ⟪r i,p⟫ + b i = ⟪r j,p⟫ + b j := by
  let d := r j-r i
  have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  let p := ((b i-b j)/‖d‖^2) • d
  have eq : ⟪d,p⟫ = b i-b j := by
    unfold p
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  unfold d at eq
  rw [inner_sub_left] at eq
  exact ⟨p, by linarith⟩

omit [FiniteDimensional ℝ W] in
theorem chartArea_piece (r : V → W) (b : V → ℝ) (i j : V) {C : ℝ} (pos : 0 < C)
    (p : W) (hp : ⟪r i,p⟫ + b i = ⟪r j,p⟫ + b j)
    (A : Plane W →ₗᵢ[ℝ] W) (ha : ∀ x, (∃ y, A y = x) ↔ ⟪r j-r i,x⟫ = 0) :
    AreaPiece r b i j C (chartArea r b i j C p A) := by
  refine ⟨chartArea_support _ _ _ _ _ _ _, ?_⟩
  intro c hc B hb f hf
  rw [chartArea_integral r b i j pos p A f hf,
    chartArea_change r b i j hp hc A B ha hb (fun x => f x * (C * Real.exp (-(‖x‖^2)/2)))]

omit [Fintype V] [BorelSpace W] in
theorem piece_symm {r : V → W} {b : V → ℝ} {i j : V} {C : ℝ} {μ ν : Measure W}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hne : r j-r i ≠ 0)
    (p : AreaPiece r b i j C μ) (q : AreaPiece r b j i C ν) : μ = ν := by
  obtain ⟨c, hc⟩ := sheet_point r b i j hne
  obtain ⟨A, ha⟩ := area_chart hne
  have hrev (x : W) : (∃ y, A y = x) ↔ ⟪r i-r j,x⟫ = 0 := by
    rw [ha x, ← neg_sub (r j) (r i), inner_neg_left, neg_eq_zero]
  have hs : {u | strictPair r b i j (c + A u)} =
      {u | strictPair r b j i (c + A u)} := Set.ext fun _ => strictPair_comm
  apply Measure.ext
  intro S hS
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
  change μ.real S = ν.real S
  have hf : Measurable (S.indicator (1 : W → ℝ)) := measurable_const.indicator hS
  rw [← integral_indicator_one hS, ← integral_indicator_one hS,
    p.chart c hc A ha _ hf, q.chart c hc.symm A hrev _ hf, hs, norm_sub_rev (r j) (r i)]

theorem area_exists (r : V → W) (b : V → ℝ) (C : ℝ)
    (inj : Function.Injective r) (pos : 0 < C) :
    ∃ μ : V → V → Measure W, Area r b (fun x => C * Real.exp (-(‖x‖^2)/2)) μ ∧
      (∀ i j, IsFiniteMeasure (μ i j)) ∧ ∀ i j, μ i j = μ j i := by
  have exist (i j : V) : ∃ ν : Measure W,
      IsFiniteMeasure ν ∧ (i ≠ j → AreaPiece r b i j C ν) := by
    by_cases h : i = j
    · exact ⟨0, inferInstance, fun ne => (ne h).elim⟩
    have ne := sub_ne_zero.mpr (inj.ne (Ne.symm h))
    obtain ⟨p, hp⟩ := sheet_point r b i j ne
    obtain ⟨A, ha⟩ := area_chart ne
    exact ⟨chartArea r b i j C p A, chartArea_finite _ _ _ _ _ _ _,
      fun _ => chartArea_piece r b i j pos p hp A ha⟩
  choose μ hμ using exist
  refine ⟨μ, ?_, fun i j => (hμ i j).1, ?_⟩
  · refine ⟨by fun_prop, fun x => mul_pos pos (Real.exp_pos _),
      fun i j ne => ((hμ i j).2 ne).support, ?_⟩
    intro i j ne c hc A ha f hf
    exact ((hμ i j).2 ne).chart c hc A ha f hf.measurable
  · intro i j
    by_cases he : i = j
    · rw [he]
    have hi := (hμ i j).1
    have hj := (hμ j i).1
    exact piece_symm (sub_ne_zero.mpr (inj.ne (Ne.symm he)))
      ((hμ i j).2 he) ((hμ j i).2 (Ne.symm he))

set_option pp.fullNames true in
#print axioms WinterRadial.chartArea_piece
set_option pp.fullNames true in
#print axioms WinterRadial.piece_symm
set_option pp.fullNames true in
#print axioms WinterRadial.area_exists
end WinterRadial
end
end

/- Source file Formal/Lean/WinterCanonical.lean -/
section
open Set MeasureTheory Filter Topology WinterRadial WinterBump WinterStar WinterBounds
open scoped RealInnerProductSpace
noncomputable section
namespace WinterVariation
set_option maxHeartbeats 1300000
variable {W V Y : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]
  [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace Y]
  {α : V → ℝ} {r : ℝ → V → W} {b : ℝ → V → ℝ}
  {s : ℝ} {p : Path α r b} {c : Chart p s Y}

def scaleFactor (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :=
    (Real.sqrt (2 * Real.pi))⁻¹ ^ Module.finrank ℝ W

omit [DecidableEq V] in
/-- An actual family of finite measures on the strict two-winner loci. -/
theorem measures_exist (p : Path α r b) (hs : s ∈ I) :
    ∃ μ : V → V → Measure W,
       Area (r s) (b s) (fun x => scaleFactor W * Real.exp (-(‖x‖^2)/2)) μ ∧
       (∀ i j, IsFiniteMeasure (μ i j)) ∧ ∀ i j, μ i j = μ j i :=
  area_exists (r s) (b s) (scaleFactor W) (p.distinct s hs)
    (by unfold scaleFactor; positivity)

def surfaces (p : Path α r b) (hs : s ∈ I) := (measures_exist p hs).choose

structure Analytic (c : Chart p s Y) (hs : s ∈ I) : Prop where
  pairs : Edges c.z.e c.z.f
  matched : ∀ a, c.z.μ a = surfaces p hs (c.z.e a) (c.z.f a)
  scores : ∀ a, ∃ M, ∀ x, ‖fderiv ℝ (c.data.S a) x‖ ≤ M
  bulk : ∀ i z ε, 0 < ε →
    Volume c.data (direction c.z.e c.z.f i (bump z ε))

def Analytic.physical {hs : s ∈ I} (a : Analytic c hs) : Physical c :=
  ⟨surfaces p hs,scaleFactor W,(measures_exist p hs).choose_spec.1,
    (measures_exist p hs).choose_spec.2.2,a.pairs,a.matched,a.scores,a.bulk⟩

variable {P Q : V → W} {l : Path α (lift P Q) b}

theorem strict_analytic (u : Blocks P Q) (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (inj : ∀ i j, P i = P j → Q i = Q j → i = j)
    (ne : (fun i j => ‖P i-P j‖^2) ≠ (fun i j => ‖Q i-Q j‖^2))
    (regular : ∀ b (p : Path α (lift P Q) b), p.vel = vel P Q →
      ∀ s, ∀ hi : s ∈ I, ∃ c : Chart p s Y, Analytic c hi) :
    StrictConcaveOn ℝ (Icc 0 1) (fun s => WinterWinner.value α (lift P Q s)) := by
  apply strict_physical (Y:=Y) u ha hs inj ne
  intro b p ep t ht
  obtain ⟨c,a⟩ := regular b p ep t ht
  exact ⟨c,⟨a.physical⟩⟩

theorem recover_analytic (u : Blocks P Q) (eq : l.vel = vel P Q)
    (all : ∀ s, ∀ hs : s ∈ I, ∃ c : Chart l s Y, Analytic c hs)
    {a : ℝ} (init : Tendsto (slope l) (𝓝[>] 0) (𝓝 a)) (sign : a ≤ 0)
    (best : WinterWinner.value α P ≤ WinterWinner.value α Q) :
    ∀ i j, ‖P i-P j‖^2 = ‖Q i-Q j‖^2 := by
  refine recover_physical (Y:=Y) u eq ?_ init sign best
  intro t ht
  obtain ⟨c,a⟩ := all t ht
  exact ⟨c,⟨a.physical⟩⟩

#print axioms measures_exist
#print axioms Analytic.physical
#print axioms strict_analytic
#print axioms recover_analytic
end WinterVariation
end
end

/- Source file Formal/Lean/WinterAxis.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterSlice
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

def dropAxis (a u : W) := u - ⟪a,u⟫ • a
def splice (a : W) (w : W × ℝ) := dropAxis a w.1 + w.2 • a

omit [FiniteDimensional ℝ W] [BorelSpace W] [MeasurableSpace W] in
theorem dual_drop (a u v : W) : ⟪dropAxis a u,v⟫ = ⟪u,dropAxis a v⟫ := by
  simp only [dropAxis, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm a u]
  ring

omit [FiniteDimensional ℝ W] in
theorem splice_meas (a : W) : Measurable (splice a) := by
  apply Continuous.measurable
  unfold splice dropAxis
  fun_prop

theorem splice_law {a : W} (ha : ‖a‖ = 1) :
    ((stdGaussian W).prod (gaussianReal 0 1)).map (splice a) = stdGaussian W := by
  apply Measure.ext_of_charFun
  funext t
  have K : ‖dropAxis a t‖^2 + ⟪a,t⟫^2 = ‖t‖^2 := by
    rw [dropAxis, norm_sub_sq_real, norm_smul, ha, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm t a]
    ring
  have f : (fun z : W × ℝ => Complex.exp ((⟪splice a z,t⟫ : ℂ)*Complex.I)) =
      (fun z => Complex.exp ((⟪z.1,dropAxis a t⟫ : ℂ)*Complex.I) *
        Complex.exp ((⟪a,t⟫ : ℂ)*z.2*Complex.I)) := by
    funext z
    rw [← Complex.exp_add]
    simp only [splice,inner_add_left,dual_drop,real_inner_smul_left,
      Complex.ofReal_add, Complex.ofReal_mul]
    congr 1
    ring
  rw [charFun_apply,integral_map (splice_meas a).aemeasurable (by fun_prop), f,
    integral_prod_mul (fun x => Complex.exp ((⟪x,dropAxis a t⟫ : ℂ)*Complex.I))
      (fun q : ℝ => Complex.exp ((⟪a,t⟫ : ℂ)*q*Complex.I)), ← charFun_apply,
      ← charFun_apply_real, charFun_stdGaussian, charFun_gaussianReal, charFun_stdGaussian,
      ← Complex.exp_add]
  simp only [Complex.ofReal_zero,NNReal.coe_one,Complex.ofReal_one]
  congr 1
  have L := congrArg (fun x : ℝ => (x:ℂ)) K
  simp only [Complex.ofReal_add,Complex.ofReal_pow] at L
  linear_combination -L/2

def row (a x : W) := innerSL ℝ (dropAxis a x)

def frame (a : W) (r : V → W) (b : V → ℝ) : Gaps V W :=
  ⟨fun i => ⟪a,r i⟫, fun i => row a (r i), b⟩

omit [Fintype V] [DecidableEq V] [Nonempty V] [FiniteDimensional ℝ W] [MeasurableSpace W]
    [BorelSpace W] in
theorem read (a : W) (r : V → W) (b : V → ℝ) (i : V) (w : W × ℝ) :
    (frame a r b).score i w.1 w.2 = ⟪r i,splice a w⟫ + b i := by
  simp only [frame, Gaps.score,row,innerSL_apply_apply,dual_drop,splice,inner_add_right,
    real_inner_smul_right,real_inner_comm a (r i)]
  ring

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem frame_cell (a : W) (r : V → W) (b : V → ℝ) (i : V) (w : W × ℝ) :
    (frame a r b).cell i w = (domain r b i).indicator (1 : W → ℝ) (splice a w) := by
  have he : splice a w ∈ domain r b i ↔
      ∀ j ∈ Gaps.others i, 0 ≤ ((frame a r b).versus i).score j w.1 w.2 := by
    change ⟪r i,splice a w⟫ + b i = top r b (splice a w) ↔ _
    simp only [Gaps.versus_score,read, sub_nonneg]
    constructor
    · intro hi j _
      rw [hi]
      exact Finset.le_sup' (fun j => ⟪r j,splice a w⟫ + b j) (Finset.mem_univ j)
    · intro h
      refine le_antisymm (Finset.le_sup' (fun j => ⟪r j,splice a w⟫ + b j)
        (Finset.mem_univ i)) (Finset.sup'_le _ _ ?_)
      intro j hj
      by_cases ji : j = i
      · rw [ji]
      exact h j (Finset.mem_erase.mpr ⟨ji,hj⟩)
  by_cases h : splice a w ∈ domain r b i
  · rw [indicator_of_mem h]
    exact Finset.prod_eq_one fun j hj => ite_eq_left (he.mp h j hj)
  rw [indicator_of_notMem h]
  have hn := mt he.mpr h
  push Not at hn
  obtain ⟨j,hj,h⟩ := hn
  exact Finset.prod_eq_zero hj (ite_eq_right (not_le.mpr h))

#print axioms splice_law
#print axioms frame_cell
end WinterSlice
end
end

/- Source file Formal/Lean/WinterSliceLaw.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterSlice
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

variable {a : W}

theorem frame_mass (ha : ‖a‖ = 1) (r : V → W) (b : V → ℝ) (i : V) :
    (frame a r b).probability i = mass r b i := by
  rw [mass, ← integral_indicator_one (meas r b i), ← splice_law ha,
    integral_map (splice_meas a).aemeasurable
      ((show Measurable (1 : W → ℝ) from measurable_const).indicator (meas r b i)).aestronglyMeasurable]
  unfold Gaps.probability Gaps.mass
  apply integral_congr_ae
  apply ae_of_all
  intro z
  simp only [zero_mul,add_zero,one_mul]
  exact frame_cell a r b i z

theorem frame_integral (ha : ‖a‖ = 1) (r z : V → W) (b c : V → ℝ) (i : V) :
    (frame a r b).moment (frame a z c) i =
        ⟪z i,moment r b i⟫ + mass r b i * c i := by
  have E : (∫ x in domain r b i, (⟪z i,x⟫ + c i) ∂stdGaussian W) =
        ⟪z i,moment r b i⟫ + mass r b i * c i := by
    have H : Integrable (fun x : W => x) ((stdGaussian W).restrict (domain r b i)) :=
      (IsGaussian.integrable_id (μ:=stdGaussian W)).restrict
    rw [integrate H,setIntegral_const,smul_eq_mul]
    rfl
  have hm : Measurable (fun x : W => ⟪z i,x⟫ + c i) := by fun_prop
  rw [← E, ← integral_indicator (meas r b i), ← splice_law ha,
    integral_map (splice_meas a).aemeasurable (hm.indicator (meas r b i)).aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  change (frame a z c).score i u.1 u.2 * (frame a r b).cell i u = _
  simp only [read, frame_cell]
  by_cases h : splice a u ∈ domain r b i
  · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, mul_one]
  rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]

omit [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace W] [BorelSpace W]
    [FiniteDimensional ℝ W] in
theorem frame_one (a : W) (c : V → ℝ) :
    frame a (fun _ => 0) c = Gaps.scalar c := by
  simp [frame,Gaps.scalar,row,dropAxis]

omit [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace W] [BorelSpace W]
    [FiniteDimensional ℝ W] in
theorem frame_axis (ha : ‖a‖ = 1) :
    frame a (fun _ : V => a) (fun _ => 0) = Gaps.qtest := by
  simp [frame,Gaps.qtest,row,dropAxis,ha]

omit [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] in
theorem row_derivative {u : ℝ → W} {v : W} {s : ℝ} (a : W) (du : HasDerivAt u v s) :
    HasDerivAt (fun t => row a (u t)) (row a v) s := by
  have h : HasDerivAt (fun t => ⟪a,u t⟫) ⟪a,v⟫ s := by
    simpa using (hasDerivAt_const s a).inner ℝ du
  have g : HasDerivAt (fun t => dropAxis a (u t)) (dropAxis a v) s := by
    exact du.sub (h.smul_const a)
  exact (innerSL ℝ (E:=W)).hasFDerivAt.comp_hasDerivAt s g

#print axioms frame_mass
#print axioms frame_integral
#print axioms row_derivative
end WinterSlice
end
end

/- Source file Formal/Lean/WinterSliceMass.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterSlice
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {r : ℝ → V → W} {b : ℝ → V → ℝ} {w : V → W} {d : V → ℝ} {a : W} {s : ℝ}

omit [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace W] [BorelSpace W]
    [FiniteDimensional ℝ W] in
theorem axis_derivative (a : W) (dr : ∀ i, HasDerivAt (fun t => r t i) (w i) s)
    (i : V) : HasDerivAt (fun t => ⟪a,r t i⟫) ⟪a,w i⟫ s := by
  simpa using (hasDerivAt_const s a).inner ℝ (dr i)

theorem slice_derivative (ha : ‖a‖ = 1) (h : Function.Injective (fun i => ⟪a,r s i⟫))
    (hp : ∀ i, WinterWinner.mass (r s) (b s) i ≠ 0)
    (dr : ∀ i, HasDerivAt (fun t => r t i) (w i) s)
    (db : ∀ i, HasDerivAt (fun t => b t i) (d i) s)
    (T : Gaps V W) (i : V) :
    HasDerivAt (fun t => (frame a (r t) (b t)).moment T i)
      (∑ j ∈ Finset.univ.erase i, ∫ y,
        (frame a (r s) (b s)).direct T (frame a w d) i j y ∂stdGaussian W) s := by
  have n : ∀ i, (frame a (r s) (b s)).probability i ≠ 0 :=
    fun i => by rw [frame_mass ha]; exact hp i
  exact Gaps.moment_deriv T (frame a w d) (R:=fun t => frame a (r t) (b t)) i
    (axis_derivative a dr) (fun j => row_derivative a (dr j)) db h
    ((frame a (r s) (b s)).regular_of_strict h
      ((frame a (r s) (b s)).strict_of_probability h n))

theorem mass_derivative (ha : ‖a‖ = 1) (h : Function.Injective (fun i => ⟪a,r s i⟫))
    (hp : ∀ i, WinterWinner.mass (r s) (b s) i ≠ 0)
    (dr : ∀ i, HasDerivAt (fun t => r t i) (w i) s)
    (db : ∀ i, HasDerivAt (fun t => b t i) (d i) s) (i : V) :
    HasDerivAt (fun t => WinterWinner.mass (r t) (b t) i)
      (∑ j ∈ Finset.univ.erase i, ∫ y,
        (frame a (r s) (b s)).direct (Gaps.scalar (fun _ => 1))
          (frame a w d) i j y ∂stdGaussian W) s := by
  have HD := slice_derivative ha h hp dr db (Gaps.scalar (fun _ => 1)) i
  have E (t : ℝ) : (frame a (r t) (b t)).moment (Gaps.scalar (fun _ => 1)) i =
      WinterWinner.mass (r t) (b t) i := by
    rw [← frame_one a,frame_integral ha]
    simp
  simp_rw [E] at HD
  exact HD

theorem affine_derivative (ha : ‖a‖ = 1) (h : Function.Injective (fun i => ⟪a,r s i⟫))
    (hp : ∀ i, WinterWinner.mass (r s) (b s) i ≠ 0)
    (dr : ∀ i, HasDerivAt (fun t => r t i) (w i) s)
    (db : ∀ i, HasDerivAt (fun t => b t i) (d i) s) (z : V → W) (c : V → ℝ) :
    HasDerivAt (fun t => ∑ i, (⟪z i,M r b t i⟫ + mass (r t) (b t) i * c i))
      ((1/2:ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, ∫ y,
        (frame a (r s) (b s)).crossing (frame a z c) (frame a w d) i j y ∂stdGaussian W) s := by
  have n : ∀ i, (frame a (r s) (b s)).probability i ≠ 0 :=
    fun i => by rw [frame_mass ha]; exact hp i
  have D := Gaps.aggregate_nonzero (frame a z c) (frame a w d)
    (R:=fun t => frame a (r t) (b t))
    (axis_derivative a dr) (fun j => row_derivative a (dr j)) db h n
  simp_rw [frame_integral ha] at D
  exact D

#print axioms mass_derivative
#print axioms affine_derivative
end WinterSlice
end
end
