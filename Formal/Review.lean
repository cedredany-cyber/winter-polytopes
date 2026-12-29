module
/- Lean module port of Daniel Kanaan, Winter supplement 1.0.0.
   Imports and visibility changed for Lean 4.36.0. -/
public import Formal.Lean.WinterConformity
public import Formal.Criterion

@[expose] public section

open MeasureTheory Set Filter Topology WinterDistances WinterSingular WinterEndpoint WinterBridge
noncomputable section
namespace WinterReview
set_option maxHeartbeats 1600000

/-- Only the ordinary second derivative at the specified point is used
for this local estimate. No continuity of the second derivative is needed. -/
theorem local_gap {f : ℝ → ℝ} {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (hf : ∀ t ∈ Ioo (0:ℝ) 1, Down f t) :
    ∃ c > (0:ℝ), ∃ r > (0:ℝ), ∀ x : ℝ, |x-s| < r →
        f x ≤ f s + deriv f s * (x-s) - c*(x-s)^2 := by
  let c := -(deriv (deriv f) s)/4
  have neg := (hf s hs).2.2
  have hc : 0 < c := by dsimp [c]; linarith
  have le : deriv (deriv f) s < -2*c := by dsimp [c]; linarith
  have hlim := ((hf s hs).2.1.hasDerivAt.tendsto_slope).eventually (gt_mem_nhds le)
  obtain ⟨e,he,hball⟩ := Metric.mem_nhdsWithin_iff.mp hlim
  have sl (z : ℝ) (hz : z ≠ s) (h : |z-s| < e) :
      (deriv f z - deriv f s)/(z-s) < -2*c := by
    have d : z ∈ Metric.ball s e := by simpa [Metric.mem_ball, Real.dist_eq] using h
    have a : slope (deriv f) s z < -2*c := hball ⟨d,hz⟩
    rwa [slope_def_field] at a
  let r := min e (min s (1-s))
  have hr : 0 < r := lt_min he (lt_min hs.1 (sub_pos.mpr hs.2))
  refine ⟨c,hc,r,hr,?_⟩
  let g (x : ℝ) := f x - deriv f s * (x-s) + c*(x-s)^2
  let dg (z : ℝ) := deriv f z - deriv f s + 2*c*(z-s)
  have diff (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) : HasDerivAt g (dg z) z := by
    have sub : HasDerivAt (fun t : ℝ => t-s) 1 z := (hasDerivAt_id' z).sub_const s
    have h := ((hf z hz).1.hasDerivAt.sub (sub.const_mul (deriv f s))).add
      ((sub.fun_pow 2).const_mul c)
    change HasDerivAt g (deriv f z - deriv f s * 1 +
      c * ((2:ℕ) * (z-s) ^ (2-1:ℕ) * 1)) z at h
    convert h using 1
    unfold dg
    norm_num
    ring
  intro x hx
  have de := abs_lt.mp ((lt_min_iff.mp hx).1)
  have ds := abs_lt.mp (lt_min_iff.mp (lt_min_iff.mp hx).2).1
  have dt := abs_lt.mp (lt_min_iff.mp (lt_min_iff.mp hx).2).2
  have xx : 0 < x := by linarith
  have yy : x < 1 := by linarith
  suffices v : g x ≤ g s by
    simp only [g,sub_self,mul_zero,sub_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,add_zero] at v
    linarith
  rcases lt_trichotomy x s with h|h|h
  · have hx' (z : ℝ) (hz : z ∈ Icc x s) :=
      diff z ⟨xx.trans_le hz.1,hz.2.trans_lt hs.2⟩
    obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope g dg h
      (fun z hz => (hx' z hz).continuousAt.continuousWithinAt)
      (fun z hz => hx' z (Ioo_subset_Icc_self hz))
    have L := (div_lt_iff_of_neg (sub_neg.mpr hz.2)).mp
      (sl z hz.2.ne (abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩))
    have pos : 0 < dg z := by unfold dg; linarith
    rw [eq] at pos
    have lt := (lt_div_iff₀ (sub_pos.mpr h)).mp pos
    linarith
  · simp [h]
  · have hx' (z : ℝ) (hz : z ∈ Icc s x) :=
      diff z ⟨hs.1.trans_le hz.1,hz.2.trans_lt yy⟩
    obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope g dg h
      (fun z hz => (hx' z hz).continuousAt.continuousWithinAt)
      (fun z hz => hx' z (Ioo_subset_Icc_self hz))
    have L := (div_lt_iff₀ (sub_pos.mpr hz.1)).mp
      (sl z hz.1.ne' (abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩))
    have neg' : dg z < 0 := by unfold dg; linarith
    rw [eq] at neg'
    have lt := (div_lt_iff₀ (sub_pos.mpr h)).mp neg'
    linarith

variable {V : Type} [Fintype V] [Nonempty V]
/-- The nonempty vertex lists need not span the ambient space.
The definition IsEdge admits the entire segment when there are two vertices. -/
theorem all_dimensions {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F]
    {P : V → E} {Q : V → F}
    (iP : Function.Injective P) (iQ : Function.Injective Q)
    (eP : (convexHull ℝ (range P)).extremePoints ℝ = range P)
    (eQ : (convexHull ℝ (range Q)).extremePoints ℝ = range Q)
    (edges : ∀ i j, IsEdge P i j ↔ IsEdge Q i j)
    (len : ∀ i j, IsEdge P i j → dist (P i) (P j) = dist (Q i) (Q j))
    (ang : ∀ i, angle P i = angle Q i) :
    (∀ i j, dist (P i) (P j) = dist (Q i) (Q j)) ∧
    ∃ T : poly P ≃ᵢ poly Q, ∀ i, T (pt P i) = pt Q i := by
  classical
  obtain ⟨T,eq⟩ := winter_final (vertices_of_extreme eP iP) (vertices_of_extreme eQ iQ)
    (funext ang) edges (fun i j h => by simpa only [dist_eq_norm] using len i j h)
  refine ⟨?_,T,eq⟩
  intro i j
  have h := T.dist_eq (pt P i) (pt P j)
  rw [eq,eq] at h
  exact h.symm

/-- Concavity promotes a local inequality to a bound on the whole
closed interval by testing one fixed fraction of every chord. -/
theorem full_gap {f : ℝ → ℝ} {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (hf : ∀ t ∈ Ioo (0:ℝ) 1, Down f t)
    (hc : ConcaveOn ℝ (Icc (0:ℝ) 1) f) :
    ∃ k > (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1,
        f x ≤ f s + deriv f s * (x-s) - k*(x-s)^2 := by
  obtain ⟨c,cp,r,rp,h⟩ := local_gap hs hf
  let a := min r 1 / 2
  have pos : 0 < min r 1 := lt_min rp one_pos
  have ap : 0 < a := half_pos pos
  have ar : a < r := (half_lt_self pos).trans_le (min_le_left r 1)
  have au : a < 1 := (half_lt_self pos).trans_le (min_le_right r 1)
  refine ⟨c*a,mul_pos cp ap,?_⟩
  intro x hx
  have lc := hc.2 (Ioo_subset_Icc_self hs) hx (sub_nonneg.mpr au.le) ap.le (by ring)
  simp only [smul_eq_mul] at lc
  have b : |x-s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2,hx.1],by linarith [hs.1,hx.2]⟩
  have h0 := h ((1-a)*s+a*x) (by
    rw [show (1-a)*s+a*x-s=a*(x-s) by ring, abs_mul,abs_of_pos ap]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ap.le b) ar)
  apply le_of_mul_le_mul_left _ ap
  linarith only [lc,h0]

theorem quadratic {α : V → ℝ} {G H : Matrix V V ℝ}
    (ha : ∀ i, 0 ≤ α i) (hs : ∑ i, α i = 1)
    (hG : G.PosSemidef) (hH : H.PosSemidef)
    (ne : cropped α (separation V G) ≠ cropped α (separation V H))
    {s : ℝ} (ht : s ∈ Ioo (0:ℝ) 1) :
    let f := fun t : ℝ => gramObjective α ((1-t) • G + t • H)
    ∃ k > (0:ℝ), (∀ x ∈ Icc (0:ℝ) 1,
      f x ≤ f s + deriv f s * (x-s) - k*(x-s)^2) ∧
      ∀ h : ℝ, s-h ∈ Icc (0:ℝ) 1 → s+h ∈ Icc (0:ℝ) 1 →
        k*h^2 ≤ f s - (f (s+h) + f (s-h))/2 := by
  intro f
  have down (t : ℝ) (u : t ∈ Ioo (0:ℝ) 1) : Down f t :=
    (covariance_iff ha hs hG hH u).mpr ne
  let D := fun x : ℝ => (1-x) • separation V G + x • separation V H
  have mem (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : D x ∈ edm V :=
    convex_edm V (sep_mem hG) (sep_mem hH) (sub_nonneg.mpr hx.2) hx.1 (by ring)
  have eq (x : ℝ) : f x = objective α (D x) := by
    simp only [f,gramObjective,Function.comp_apply,D,map_add,map_smul]
  have cc : ConcaveOn ℝ (Icc (0:ℝ) 1) f := by
    refine ⟨convex_Icc 0 1,?_⟩
    intro x hx y hy a b ap bp ab
    have mix : D (a • x + b • y) = a • D x + b • D y := by
      funext i j
      simp only [D,smul_eq_mul,Pi.add_apply,Pi.smul_apply]
      linear_combination -(separation V G i j) * ab
    rw [eq,eq,eq,mix]
    exact (concave_nonnegative ha hs).2 (mem x hx) (mem y hy) ap bp ab
  obtain ⟨k,hk,h⟩ := full_gap ht down cc
  refine ⟨k,hk,h,?_⟩
  intro z l r
  linarith only [h _ l,h _ r]

/-- Spells out the underlying objective without any infimum over
distance realizations. Covariances may have nontrivial kernels. -/
theorem gaussian_value (α : V → ℝ) (G : Matrix V V ℝ) (hg : G.PosSemidef) :
    ∃ P : V → EuclideanSpace ℝ V, (∀ i j, inner ℝ (P i) (P j) = G i j) ∧
      gramObjective α G =
        ⨅ b : V → ℝ, ((∫ x, Finset.univ.sup' Finset.univ_nonempty
          (fun i => inner ℝ (P i) x + b i) ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ V))
          - ∑ i, α i * b i) := by
  obtain ⟨P,hP⟩ := realize_psd hg
  refine ⟨P,hP,?_⟩
  change objective α (separation V G) = WinterWinner.value α P
  rw [sep_eq hP, realizes]

/-- Conversely no positive quadratic bound at even one interior
base point is possible without a change on the positive support. -/
theorem gap_iff {α : V → ℝ} {G H : Matrix V V ℝ}
    (ha : ∀ i, 0 ≤ α i) (hs : ∑ i, α i = 1)
    (hG : G.PosSemidef) (hH : H.PosSemidef)
    {s : ℝ} (ht : s ∈ Ioo (0:ℝ) 1) :
    let f := fun t : ℝ => gramObjective α ((1-t) • G + t • H)
    (∃ k > (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1,
      f x ≤ f s + deriv f s * (x-s) - k*(x-s)^2) ↔
      cropped α (separation V G) ≠ cropped α (separation V H) := by
  intro f
  constructor
  · rintro ⟨k,hk,h⟩ same
    have flat (t : ℝ) (u : t ∈ Icc (0:ℝ) 1) : f t = gramObjective α H :=
      WinterCriterion.flat ha hs hG hH same u
    have ev : f =ᶠ[𝓝 s] (fun _ => gramObjective α H) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact flat x (Ioo_subset_Icc_self hx)
    have z : deriv f s = 0 := by rw [ev.deriv_eq,deriv_const]
    have bound := h 0 ⟨le_rfl,zero_le_one⟩
    rw [z,flat 0 ⟨le_rfl,zero_le_one⟩,flat s (Ioo_subset_Icc_self ht),zero_mul,add_zero,
      zero_sub,neg_sq] at bound
    linarith [mul_pos hk (pow_pos ht.1 2)]
  · intro diff
    obtain ⟨k,hk,g,_⟩ := quadratic ha hs hG hH diff ht
    exact ⟨k,hk,g⟩

#print axioms gaussian_value
#print axioms gap_iff

#print axioms full_gap
#print axioms quadratic
#print axioms local_gap
#print axioms all_dimensions
end WinterReview
