import PoissonBesovDichotomy.Subordination

/-!
# Contractivity of the Poisson operator on `L^p`

The Poisson operator is an average of translations against a positive kernel of total mass
`exp (-⟨μ⟩ y)`. Consequently `‖K_μ g (·, y)‖_p ≤ exp (-⟨μ⟩ y) ‖g‖_p`.
-/

noncomputable section

open MeasureTheory Real FourierTransform SchwartzMap ENNReal Set Filter
open scoped Topology RealInnerProductSpace ComplexConjugate

namespace PoissonBesovDichotomy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The heat kernel at time `t`. -/
def heatKernel (t : ℝ) (z : V) : ℝ :=
  (π / (4 * π ^ 2 * t)) ^ (Module.finrank ℝ V / 2 : ℝ) *
    Real.exp (-(π ^ 2 / (4 * π ^ 2 * t)) * ‖z‖ ^ 2)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem heatKernel_nonneg {t : ℝ} (ht : 0 < t) (z : V) : 0 ≤ heatKernel t z := by
  unfold heatKernel; positivity

theorem lintegral_heatKernel {t : ℝ} (ht : 0 < t) :
    ∫⁻ z : V, ENNReal.ofReal (heatKernel t z) = 1 := by
  have hb : 0 < π ^ 2 / (4 * π ^ 2 * t) := by positivity
  have hi : ∫ z : V, heatKernel t z = 1 := by
    unfold heatKernel
    rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb,
      ← Real.mul_rpow (by positivity) (by positivity)]
    have : π / (4 * π ^ 2 * t) * (π / (π ^ 2 / (4 * π ^ 2 * t))) = 1 := by field_simp
    rw [this, Real.one_rpow]
  have hint : Integrable (heatKernel (V := V) t) := by
    by_contra h
    rw [integral_undef h] at hi
    exact zero_ne_one hi
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => heatKernel_nonneg ht z), hi,
    ENNReal.ofReal_one]

/-- The heat semigroup as a convolution. -/
theorem heat_formula {t : ℝ} (ht : 0 < t) (g : 𝓢(V, ℂ)) (x : V) :
    ∫ ξ : V, Complex.exp ((↑(2 * π * ⟪ξ, x⟫) * Complex.I)) *
        ((Real.exp (-(t * (2 * π * ‖ξ‖) ^ 2)) : ℂ) * 𝓕 g ξ)
      = ∫ z : V, (heatKernel t (x - z) : ℂ) * g z := by
  set b : ℂ := ((4 * π ^ 2 * t : ℝ) : ℂ) with hb
  have hbre : 0 < b.re := by rw [hb, Complex.ofReal_re]; positivity
  have J : Integrable (fun w : V => Complex.exp (-b * ‖w‖ ^ 2 + 2 * π * Complex.I * ⟪x, w⟫)) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hbre _ _
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
    (μ := volume) (ν := volume) Real.continuous_fourierChar (by exact continuous_inner) J
    g.integrable
  have e1 : ∀ z : V, VectorFourier.fourierIntegral 𝐞 volume (innerₗ V)
      (fun w : V => Complex.exp (-b * ‖w‖ ^ 2 + 2 * π * Complex.I * ⟪x, w⟫)) z
      = (heatKernel t (x - z) : ℂ) := by
    intro z
    refine (fourier_gaussian_innerProductSpace' hbre x z).trans ?_
    rw [heatKernel, hb]
    push_cast
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 2
    ring
  have e2 : ∀ ξ : V, VectorFourier.fourierIntegral 𝐞 volume (innerₗ V).flip g ξ = 𝓕 g ξ := by
    intro ξ
    rw [SchwartzMap.fourier_coe, fourier_eq]
    simp [VectorFourier.fourierIntegral, real_inner_comm]
  simp only [e1, e2, smul_eq_mul] at key
  rw [key]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only
  rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  rw [hb, real_inner_comm]
  push_cast
  ring

/-- The Poisson operator as an average over the heat semigroup. -/
theorem poisson_eq_integral (μ : ℝ) (g : 𝓢(V, ℂ)) {y : ℝ} (hy : 0 < y) (x : V) :
    poisson μ g y x = ∫ t in Ioi (0 : ℝ),
      ((stableDensity y t * Real.exp (-(t * bracket μ ^ 2)) : ℝ) : ℂ) *
        ∫ z : V, (heatKernel t (x - z) : ℂ) * g z := by
  have hτ := continuous_tau (V := V) μ
  have hbr : bracket μ ^ 2 = 1 + μ ^ 2 := Real.sq_sqrt (by positivity)
  have hτ2 : ∀ ξ : V, tau μ ξ ^ 2 = bracket μ ^ 2 + (2 * π * ‖ξ‖) ^ 2 := fun ξ => by
    rw [hbr]; exact Real.sq_sqrt (by positivity)
  let K : V → ℝ → ℂ := fun ξ t => Complex.exp ((↑(2 * π * ⟪ξ, x⟫) * Complex.I)) *
    (((stableDensity y t * Real.exp (-(t * tau μ ξ ^ 2)) : ℝ) : ℂ) * 𝓕 g ξ)
  have hKm : AEStronglyMeasurable (Function.uncurry K) (volume.prod (volume.restrict (Ioi 0))) := by
    refine Measurable.aestronglyMeasurable ?_
    have h1 := (𝓕 g).continuous.measurable
    have h2 := measurable_stableDensity y
    have h3 := hτ.measurable
    simp only [K, Function.uncurry_def]
    fun_prop
  have hnorm : ∀ ξ : V, ∀ t ∈ Ioi (0 : ℝ),
      ‖K ξ t‖ = stableDensity y t * Real.exp (-(t * tau μ ξ ^ 2)) * ‖𝓕 g ξ‖ := by
    intro ξ t ht
    simp only [K]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (stableDensity_nonneg hy ht) (Real.exp_nonneg _))]
  have hKi : Integrable (Function.uncurry K) (volume.prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hKm]
    constructor
    · refine ae_of_all _ fun ξ => ?_
      have h := ((Complex.ofRealCLM.integrable_comp
        (subordination (tau_pos μ ξ) hy).1).mul_const (𝓕 g ξ)).const_mul
          (Complex.exp ((↑(2 * π * ⟪ξ, x⟫) * Complex.I)))
      refine h.congr (ae_of_all _ fun t => ?_)
      simp only [K, Function.uncurry_apply_pair, Complex.ofRealCLM_apply]
    · have : (fun ξ : V => ∫ t in Ioi (0 : ℝ), ‖Function.uncurry K (ξ, t)‖)
          = fun ξ => ‖(Real.exp (-(tau μ ξ * y)) : ℂ) * 𝓕 g ξ‖ := by
        ext ξ
        have hh : ∫ t in Ioi (0 : ℝ), ‖Function.uncurry K (ξ, t)‖
            = ∫ t in Ioi (0 : ℝ), stableDensity y t * Real.exp (-(t * tau μ ξ ^ 2)) * ‖𝓕 g ξ‖ :=
          setIntegral_congr_fun measurableSet_Ioi (hnorm ξ)
        rw [hh, integral_mul_const,
          (subordination (tau_pos μ ξ) hy).2, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
      rw [this]
      exact (integrable_poisson_symbol μ g hy.le).norm
  have h1 : poisson μ g y x = ∫ ξ : V, ∫ t in Ioi (0 : ℝ), K ξ t := by
    rw [poisson, fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [K]
    rw [integral_const_mul, integral_mul_const, integral_complex_ofReal, (subordination (tau_pos μ ξ) hy).2,
      smul_eq_mul]
  rw [h1, integral_integral_swap hKi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [← heat_formula ht, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [K, hτ2, mul_add, neg_add, Real.exp_add]
  push_cast
  ring

/-- An average of functions with `L^p` norm at most `N` against a positive kernel. -/
theorem eLpNorm_le_of_kernel {T : Type*} [MeasurableSpace T] {m : Measure T} [SFinite m]
    {w : T → ℝ≥0∞} (hw : Measurable w) (hw' : ∫⁻ t, w t ∂m ≠ ∞) {F : T × V → ℂ} (hF : Measurable F)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {N : ℝ≥0∞}
    (hN : ∀ t, ∫⁻ x, ‖F (t, x)‖ₑ ^ p.toReal ≤ N ^ p.toReal) {f : V → ℂ}
    (hf : AEStronglyMeasurable f volume) (h : ∀ x, ‖f x‖ₑ ≤ ∫⁻ t, w t * ‖F (t, x)‖ₑ ∂m) :
    eLpNorm f p volume ≤ (∫⁻ t, w t ∂m) * N := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hp1 : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal one_ne_top hp').2 hp
  set W := ∫⁻ t, w t ∂m with hW
  have hJ : ∀ x, ‖f x‖ₑ ^ p.toReal ≤ W ^ (p.toReal - 1) * ∫⁻ t, w t * ‖F (t, x)‖ₑ ^ p.toReal ∂m := by
    intro x
    have hFx : Measurable fun t => ‖F (t, x)‖ₑ := (hF.comp measurable_prodMk_right).eNorm
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := m.withDensity w) hp
      hFx.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hFx.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hFx.aestronglyMeasurable] at h1
    simp only [eNorm_eq_self] at h1
    rw [lintegral_withDensity_eq_lintegral_mul _ hw hFx,
      lintegral_withDensity_eq_lintegral_mul _ hw (hFx.pow_const _),
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    simp only [Pi.mul_apply] at h1
    calc ‖f x‖ₑ ^ p.toReal ≤ (∫⁻ t, w t * ‖F (t, x)‖ₑ ∂m) ^ p.toReal :=
          ENNReal.rpow_le_rpow (h x) hpos.le
      _ ≤ _ := ENNReal.rpow_le_rpow h1 hpos.le
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hpos.ne',
          ENNReal.rpow_one, ← ENNReal.rpow_mul, mul_comm]
        congr 2
        simp only [ENNReal.toReal_one]
        field_simp
  have hswap : ∫⁻ x, ∫⁻ t, w t * ‖F (t, x)‖ₑ ^ p.toReal ∂m ≤ W * N ^ p.toReal := by
    rw [lintegral_lintegral_swap (f := fun x t => w t * ‖F (t, x)‖ₑ ^ p.toReal)
      (by
        have h2 : Measurable fun z : V × T => ‖F (z.2, z.1)‖ₑ :=
          (hF.comp measurable_swap).eNorm
        exact ((hw.comp measurable_snd).mul (h2.pow_const _)).aemeasurable)]
    calc ∫⁻ t, ∫⁻ x, w t * ‖F (t, x)‖ₑ ^ p.toReal ∂volume ∂m
        ≤ ∫⁻ t, w t * N ^ p.toReal ∂m := lintegral_mono fun t => by
          have h3 : Measurable fun x => ‖F (t, x)‖ₑ ^ p.toReal :=
            (hF.comp measurable_prodMk_left).eNorm.pow_const _
          exact (lintegral_const_mul (w t) h3).le.trans (mul_le_mul_right (hN t) _)
      _ = _ := lintegral_mul_const _ hw
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hf, one_div,
    ENNReal.rpow_inv_le_iff hpos, ENNReal.mul_rpow_of_nonneg _ _ hpos.le]
  calc ∫⁻ x, ‖f x‖ₑ ^ p.toReal
      ≤ ∫⁻ x, W ^ (p.toReal - 1) * ∫⁻ t, w t * ‖F (t, x)‖ₑ ^ p.toReal ∂m := lintegral_mono hJ
    _ = W ^ (p.toReal - 1) * ∫⁻ x, ∫⁻ t, w t * ‖F (t, x)‖ₑ ^ p.toReal ∂m :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hw')
    _ ≤ W ^ (p.toReal - 1) * (W * N ^ p.toReal) := by gcongr
    _ = W ^ p.toReal * N ^ p.toReal := by
        rw [← mul_assoc]
        congr 1
        nth_rewrite 2 [← ENNReal.rpow_one W]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]
        congr 1; ring

/-- The Poisson operator is a contraction on `L^p`, with the exponential decay of its symbol at the
origin. -/
theorem eLpNorm_poisson_le (μ : ℝ) (g : 𝓢(V, ℂ)) {y : ℝ} (hy : 0 < y) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) :
    eLpNorm (poisson μ g y) p volume
      ≤ ENNReal.ofReal (Real.exp (-(bracket μ * y))) * eLpNorm g p volume := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  let w₁ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (stableDensity y t * Real.exp (-(t * bracket μ ^ 2)))
  let w : ℝ × V → ℝ≥0∞ := fun z => w₁ z.1 * ENNReal.ofReal (heatKernel z.1 z.2)
  have hw₁ : Measurable w₁ := by
    have := measurable_stableDensity y
    simp only [w₁]; fun_prop
  have hw : Measurable w := by
    simp only [w, heatKernel]; fun_prop
  have hS := subordination (bracket_pos μ) hy
  have hW₁ : ∫⁻ t in Ioi (0 : ℝ), w₁ t = ENNReal.ofReal (Real.exp (-(bracket μ * y))) := by
    rw [← hS.2, ofReal_integral_eq_lintegral_ofReal hS.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (stableDensity_nonneg hy ht) (Real.exp_nonneg _)
  have hW : ∫⁻ z, w z ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure V))
      = ENNReal.ofReal (Real.exp (-(bracket μ * y))) := by
    rw [lintegral_prod _ hw.aemeasurable, ← hW₁]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [w]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_heatKernel ht, mul_one]
  rw [← hW]
  refine eLpNorm_le_of_kernel (F := fun z : (ℝ × V) × V => g (z.2 - z.1.2)) hw
    (by rw [hW]; exact ENNReal.ofReal_ne_top)
    (g.continuous.measurable.comp (by fun_prop)) hp hp' (fun t => ?_)
    (continuous_poisson μ g hy.le).aestronglyMeasurable fun x => ?_
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' g.continuous.aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hpos.ne', ENNReal.rpow_one]
    exact (lintegral_sub_right_eq_self (fun x : V => ‖g x‖ₑ ^ p.toReal) t.2).le
  · rw [poisson_eq_integral μ g hy x, lintegral_prod _ (by
      have : Measurable fun z : ℝ × V => ‖g (x - z.2)‖ₑ :=
        (g.continuous.measurable.comp (by fun_prop)).eNorm
      exact (hw.mul this).aemeasurable)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have h0 := mul_nonneg (stableDensity_nonneg hy ht) (Real.exp_nonneg (-(t * bracket μ ^ 2)))
    rw [eNorm_mul]
    simp only [w, mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul' (le_of_eq ?_) ?_
    · rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h0]
    · refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      rw [← lintegral_sub_left_eq_self (fun z => ‖((heatKernel t (x - z) : ℝ) : ℂ) * g z‖ₑ) x]
      refine lintegral_congr fun z => ?_
      have hz : x - (x - z) = z := by abel
      change ‖((heatKernel t (x - (x - z)) : ℝ) : ℂ) * g (x - z)‖ₑ = _
      rw [hz, eNorm_mul, ← ofReal_norm (↑(heatKernel t z) : ℂ), Complex.norm_real,
        Real.norm_of_nonneg (heatKernel_nonneg ht z)]

theorem lintegral_exp_neg {b : ℝ} (hb : 0 < b) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(b * y))) = ENNReal.ofReal b⁻¹ := by
  have h1 : IntegrableOn (fun y : ℝ => Real.exp (-b * y)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have h2 : ∫ y in Ioi (0 : ℝ), Real.exp (-b * y) = b⁻¹ := by
    rw [integral_exp_mul_Ioi (by linarith)]
    simp
  rw [← h2, ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun y => (Real.exp_nonneg _))]
  simp

/-- The uniform estimate `⟨μ⟩^(1/ρ) ‖K_μ g‖_{L^ρ(ℝ₊; L^p)} ≤ ‖g‖_p`. -/
theorem mixedNorm_poisson_le (μ : ℝ) (g : 𝓢(V, ℂ)) {ρ p : ℝ≥0∞} (hρ : 1 ≤ ρ) (hp : 1 ≤ p)
    (hp' : p ≠ ∞) :
    ENNReal.ofReal (bracket μ ^ (1 / ρ.toReal)) * mixedNorm ρ p (poisson μ g)
      ≤ eLpNorm g p volume := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hρ0 : ρ ≠ 0 := (lt_of_lt_of_le one_pos hρ).ne'
  have hm := (aemeasurable_eLpNorm_poisson μ g hp0 hp').aestronglyMeasurable
  have hB := bracket_pos μ
  rw [mixedNorm]
  by_cases hρ' : ρ = ∞
  · subst hρ'
    rw [show (1 : ℝ) / (∞ : ℝ≥0∞).toReal = 0 by simp, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      eLpNorm_exponent_top hm]
    refine eLpNormEssSup_le_of_ae_eNorm_bound
      (f := fun y => eLpNorm (poisson μ g y) p volume) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [eNorm_eq_self]
    refine (eLpNorm_poisson_le μ g hy hp hp').trans (mul_le_of_le_one_left' ?_)
    exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2
      (neg_nonpos.2 (mul_nonneg hB.le (le_of_lt hy))))
  · have hpos : 0 < ρ.toReal := ENNReal.toReal_pos hρ0 hρ'
    have h1 : 1 ≤ ρ.toReal := by simpa using (ENNReal.toReal_le_toReal one_ne_top hρ').2 hρ
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hρ0 hρ' hm]
    have key : ∫⁻ y in Ioi (0 : ℝ), ‖eLpNorm (poisson μ g y) p volume‖ₑ ^ ρ.toReal
        ≤ ENNReal.ofReal (bracket μ)⁻¹ * eLpNorm g p volume ^ ρ.toReal := by
      calc _ ≤ ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(bracket μ * y))) *
            eLpNorm g p volume ^ ρ.toReal := by
            refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
            rw [eNorm_eq_self]
            refine (ENNReal.rpow_le_rpow (eLpNorm_poisson_le μ g hy hp hp') hpos.le).trans ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le]
            gcongr
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hpos.le, ← Real.exp_mul]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            have := mul_nonneg hB.le (le_of_lt (mem_Ioi.1 hy))
            nlinarith
        _ = _ := by
            rw [lintegral_mul_const _ (by fun_prop), lintegral_exp_neg hB]
    calc _ ≤ ENNReal.ofReal (bracket μ ^ (1 / ρ.toReal)) *
          (ENNReal.ofReal (bracket μ)⁻¹ * eLpNorm g p volume ^ ρ.toReal) ^ (1 / ρ.toReal) := by
          gcongr
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hpos.ne', ENNReal.rpow_one,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), Real.inv_rpow hB.le,
            mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

end PoissonBesovDichotomy
