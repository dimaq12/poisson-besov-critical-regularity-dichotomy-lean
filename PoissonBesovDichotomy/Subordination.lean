import PoissonBesovDichotomy.Poisson

/-!
# The subordination formula

For `a, y > 0` we prove
`∫₀^∞ (y / (2 √π)) t^(-3/2) exp (-y² / (4 t)) exp (-t a²) dt = exp (-a y)`.
-/

noncomputable section

open MeasureTheory Real Set Filter ENNReal
open scoped Topology

namespace PoissonBesovDichotomy

/-- The primitive of the Gaussian function. -/
def erfPrim (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2)

theorem hasDerivAt_erfPrim (x : ℝ) : HasDerivAt erfPrim (Real.exp (-x ^ 2)) x :=
  (by fun_prop : Continuous fun s : ℝ => Real.exp (-s ^ 2)).integral_hasStrictDerivAt 0 x
    |>.hasDerivAt

theorem tendsto_erfPrim_atTop : Tendsto erfPrim atTop (𝓝 (√π / 2)) := by
  have h1 : IntegrableOn (fun s : ℝ => Real.exp (-1 * s ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq one_pos).integrableOn
  have h2 := intervalIntegral_tendsto_integral_Ioi 0 h1 tendsto_id
  rw [integral_gaussian_Ioi, div_one] at h2
  refine h2.congr fun x => ?_
  simp [erfPrim]

theorem erfPrim_neg (x : ℝ) : erfPrim (-x) = -erfPrim x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) (fun s : ℝ => Real.exp (-s ^ 2))
  simp only [neg_sq, neg_zero] at h
  rw [erfPrim, erfPrim, h, intervalIntegral.integral_symm]

theorem tendsto_erfPrim_atBot : Tendsto erfPrim atBot (𝓝 (-(√π / 2))) := by
  have h := (tendsto_erfPrim_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun x => ?_
  simp [erfPrim_neg]

/-- The density of the one-sided stable law of order `1/2`. -/
def stableDensity (y t : ℝ) : ℝ := y / (2 * √π * (t * √t)) * Real.exp (-(y ^ 2 / (4 * t)))

theorem stableDensity_nonneg {y t : ℝ} (hy : 0 < y) (ht : 0 < t) : 0 ≤ stableDensity y t := by
  unfold stableDensity; positivity

theorem measurable_stableDensity (y : ℝ) : Measurable (stableDensity y) := by
  unfold stableDensity; fun_prop

/-- The primitive used for the subordination formula. -/
def subPrim (a y t : ℝ) : ℝ :=
  (Real.exp (-(a * y)) * erfPrim (a * √t - y / (2 * √t))
    - Real.exp (a * y) * erfPrim (a * √t + y / (2 * √t))) / √π

theorem hasDerivAt_subPrim (a y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (subPrim a y) (stableDensity y t * Real.exp (-(t * a ^ 2))) t := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hπ : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hst : √t ^ 2 = t := Real.sq_sqrt ht.le
  have h0 : HasDerivAt (fun t : ℝ => √t) (1 / (2 * √t)) t := Real.hasDerivAt_sqrt ht.ne'
  have h1 : HasDerivAt (fun t : ℝ => y / (2 * √t)) (-(y / (4 * (t * √t)))) t := by
    have h := ((h0.const_mul 2).inv (by positivity)).const_mul y
    have hfun : (fun t : ℝ => y / (2 * √t)) = fun x => y * (fun y : ℝ => 2 * √y)⁻¹ x := by
      ext x; exact div_eq_mul_inv _ _
    rw [hfun]
    refine h.congr_deriv ?_
    rw [mul_pow, hst]
    field_simp
    ring
  have hf := (hasDerivAt_erfPrim _).comp t ((h0.const_mul a).sub h1)
  have hg := (hasDerivAt_erfPrim _).comp t ((h0.const_mul a).add h1)
  have H := ((hf.const_mul (Real.exp (-(a * y)))).sub (hg.const_mul (Real.exp (a * y)))).div_const √π
  refine H.congr_deriv ?_
  have e1 : Real.exp (-(a * y)) * Real.exp (-(a * √t - y / (2 * √t)) ^ 2)
      = Real.exp (-(y ^ 2 / (4 * t))) * Real.exp (-(t * a ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have : y / (2 * √t) * √t = y / 2 := by field_simp
    have h4 : (y / (2 * √t)) ^ 2 = y ^ 2 / (4 * t) := by rw [div_pow, mul_pow, hst]; norm_num
    linear_combination (-a ^ 2) * hst + 2 * a * this - h4
  have e2 : Real.exp (a * y) * Real.exp (-(a * √t + y / (2 * √t)) ^ 2)
      = Real.exp (-(y ^ 2 / (4 * t))) * Real.exp (-(t * a ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have : y / (2 * √t) * √t = y / 2 := by field_simp
    have h4 : (y / (2 * √t)) ^ 2 = y ^ 2 / (4 * t) := by rw [div_pow, mul_pow, hst]; norm_num
    linear_combination (-a ^ 2) * hst - 2 * a * this - h4
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [stableDensity]
  linear_combination ((a * (1 / (2 * √t)) - -(y / (4 * (t * √t)))) / √π) * e1
    - ((a * (1 / (2 * √t)) + -(y / (4 * (t * √t)))) / √π) * e2

theorem tendsto_subPrim_atTop {a y : ℝ} (ha : 0 < a) :
    Tendsto (subPrim a y) atTop (𝓝 ((Real.exp (-(a * y)) - Real.exp (a * y)) / 2)) := by
  have hπ : 0 < √π := Real.sqrt_pos.2 pi_pos
  have h1 : Tendsto (fun t : ℝ => a * √t) atTop atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop ha
  have h2 : Tendsto (fun t : ℝ => y / (2 * √t)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.const_mul_atTop two_pos).const_div_atTop y
  have h3 : Tendsto (fun t : ℝ => a * √t - y / (2 * √t)) atTop atTop := by
    simpa [sub_eq_add_neg] using h1.atTop_add h2.neg
  have h4 := h1.atTop_add h2
  have H := (((tendsto_erfPrim_atTop.comp h3).const_mul (Real.exp (-(a * y)))).sub
    ((tendsto_erfPrim_atTop.comp h4).const_mul (Real.exp (a * y)))).div_const √π
  have e : (Real.exp (-(a * y)) - Real.exp (a * y)) / 2
      = (Real.exp (-(a * y)) * (√π / 2) - Real.exp (a * y) * (√π / 2)) / √π := by
    field_simp
  rw [e]
  exact H

theorem tendsto_subPrim_zero {a y : ℝ} (hy : 0 < y) :
    Tendsto (subPrim a y) (𝓝[>] 0) (𝓝 (-(Real.exp (-(a * y)) + Real.exp (a * y)) / 2)) := by
  have hπ : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hs : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with t ht using Real.sqrt_pos.2 ht
  have h1 : Tendsto (fun t : ℝ => a * √t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hs.mono_right nhdsWithin_le_nhds).const_mul a
  have h2 : Tendsto (fun t : ℝ => y / (2 * √t)) (𝓝[>] 0) atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp hs).const_mul_atTop (half_pos hy)
    refine this.congr fun t => ?_
    simp only [Function.comp_apply]
    rw [div_mul_eq_div_div, div_eq_mul_inv (y / 2)]
  have h3 : Tendsto (fun t : ℝ => a * √t - y / (2 * √t)) (𝓝[>] 0) atBot := by
    simpa [sub_eq_add_neg] using h1.add_atBot (tendsto_neg_atTop_atBot.comp h2)
  have h4 := h1.add_atTop h2
  have H := (((tendsto_erfPrim_atBot.comp h3).const_mul (Real.exp (-(a * y)))).sub
    ((tendsto_erfPrim_atTop.comp h4).const_mul (Real.exp (a * y)))).div_const √π
  have e : -(Real.exp (-(a * y)) + Real.exp (a * y)) / 2
      = (Real.exp (-(a * y)) * -(√π / 2) - Real.exp (a * y) * (√π / 2)) / √π := by
    first | (field_simp; done) | (field_simp; ring)
  rw [e]
  exact H

/-- The subordination formula. -/
theorem subordination {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    IntegrableOn (fun t => stableDensity y t * Real.exp (-(t * a ^ 2))) (Ioi 0) ∧
      ∫ t in Ioi 0, stableDensity y t * Real.exp (-(t * a ^ 2)) = Real.exp (-(a * y)) := by
  set L := -(Real.exp (-(a * y)) + Real.exp (a * y)) / 2 with hL
  set G := Function.update (subPrim a y) 0 L with hG
  have hG' : ∀ t : ℝ, 0 < t → G =ᶠ[𝓝 t] subPrim a y := fun t ht => by
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [hG, hs.ne']
  have hcont : ContinuousWithinAt G (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    have : G 0 = L := by simp [hG]
    rw [this]
    refine (tendsto_subPrim_zero hy).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [hG, (mem_Ioi.1 ht).ne']
  have hder : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G (stableDensity y t * Real.exp (-(t * a ^ 2))) t :=
    fun t ht => (hasDerivAt_subPrim a y ht).congr_of_eventuallyEq (hG' t ht)
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ stableDensity y t * Real.exp (-(t * a ^ 2)) :=
    fun t ht => mul_nonneg (stableDensity_nonneg hy ht) (Real.exp_nonneg _)
  have hlim : Tendsto G atTop (𝓝 ((Real.exp (-(a * y)) - Real.exp (a * y)) / 2)) := by
    refine (tendsto_subPrim_atTop ha).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [hG, ht.ne']
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hder hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hder hpos hlim]
  simp [hG, hL]
  ring

end PoissonBesovDichotomy
