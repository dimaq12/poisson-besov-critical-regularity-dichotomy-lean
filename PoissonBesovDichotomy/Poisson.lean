import Mathlib

/-!
# The Poisson operator of the Dirichlet problem for `1 + μ² - Δ` on a half-space

The boundary is a finite-dimensional real inner product space `V`, and the half-space is
`V × (0, ∞)`. For a Schwartz function `g` on `V` the function
`u (x, y) = (𝓕⁻ (exp (-τ y) 𝓕 g)) x`, with `τ ξ = √(1 + μ² + |2 π ξ|²)`, is the bounded solution of
`(1 + μ² - Δ) u = 0` with boundary value `g`.
-/

noncomputable section

open MeasureTheory Real FourierTransform SchwartzMap ENNReal Set Filter
open scoped Topology RealInnerProductSpace ComplexConjugate

namespace PoissonBesovDichotomy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The weight `⟨μ⟩ = (1 + μ²)^(1/2)`. -/
def bracket (μ : ℝ) : ℝ := √(1 + μ ^ 2)

theorem one_le_bracket (μ : ℝ) : 1 ≤ bracket μ := by
  rw [bracket, Real.one_le_sqrt]; nlinarith [sq_nonneg μ]

theorem bracket_pos (μ : ℝ) : 0 < bracket μ := lt_of_lt_of_le one_pos (one_le_bracket μ)

/-- The symbol `τ(ξ, μ) = (1 + μ² + |2πξ|²)^(1/2)`; the factor `2π` comes from the normalisation of
the Fourier transform. -/
def tau (μ : ℝ) (ξ : V) : ℝ := √(1 + μ ^ 2 + (2 * π * ‖ξ‖) ^ 2)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_tau (μ : ℝ) : Continuous (tau (V := V) μ) := by
  unfold tau; fun_prop

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem bracket_le_tau (μ : ℝ) (ξ : V) : bracket μ ≤ tau μ ξ :=
  Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (2 * π * ‖ξ‖)])

theorem tau_pos (μ : ℝ) (ξ : V) : 0 < tau μ ξ := lt_of_lt_of_le (bracket_pos μ) (bracket_le_tau μ ξ)

/-- The Poisson operator: `poisson μ g y x` is the value at the point `(x, y)`, `y > 0`, of the
half-space. -/
def poisson (μ : ℝ) (g : 𝓢(V, ℂ)) (y : ℝ) : V → ℂ :=
  𝓕⁻ (fun ξ : V => (Real.exp (-(tau μ ξ * y)) : ℂ) * 𝓕 g ξ)

theorem integrable_poisson_symbol (μ : ℝ) (g : 𝓢(V, ℂ)) {y : ℝ} (hy : 0 ≤ y) :
    Integrable (fun ξ : V => (Real.exp (-(tau μ ξ * y)) : ℂ) * 𝓕 g ξ) := by
  refine ((𝓕 g).integrable (μ := (volume : Measure V))).norm.mono' ?_ (ae_of_all _ fun ξ => ?_)
  · have := continuous_tau (V := V) μ
    exact (Continuous.mul (by fun_prop) (𝓕 g).continuous).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (tau_pos μ ξ).le hy)))

/-- The boundary value of the Poisson extension. -/
theorem poisson_zero (μ : ℝ) (g : 𝓢(V, ℂ)) : poisson μ g 0 = g := by
  have : (fun ξ : V => (Real.exp (-(tau μ ξ * 0)) : ℂ) * 𝓕 g ξ) = 𝓕 (g : V → ℂ) := by
    ext ξ; simp [SchwartzMap.fourier_coe]
  rw [poisson, this]
  exact g.continuous.fourierInv_fourier_eq g.integrable (by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 g).integrable)

theorem continuous_poisson (μ : ℝ) (g : 𝓢(V, ℂ)) {y : ℝ} (hy : 0 ≤ y) :
    Continuous (poisson μ g y) := by
  have h := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (L := innerₗ V) (by exact continuous_inner) (integrable_poisson_symbol μ g hy)
  have : poisson μ g y = fun x => 𝓕 (fun ξ : V => (Real.exp (-(tau μ ξ * y)) : ℂ) * 𝓕 g ξ) (-x) := by
    ext x; exact fourierInv_eq_fourier_neg _ _
  rw [this]
  exact h.comp continuous_neg

theorem stronglyMeasurable_poisson (μ : ℝ) (g : 𝓢(V, ℂ)) :
    StronglyMeasurable (fun z : V × ℝ => poisson μ g z.2 z.1) := by
  have hτ := continuous_tau (V := V) μ
  have : (fun z : V × ℝ => poisson μ g z.2 z.1) = fun z : V × ℝ => ∫ ξ : V,
      (Complex.exp ((↑(2 * π * ⟪ξ, z.1⟫) * Complex.I))) •
        ((Real.exp (-(tau μ ξ * z.2)) : ℂ) * 𝓕 g ξ) := by
    ext z; exact fourierInv_eq' _ _
  rw [this]
  refine StronglyMeasurable.integral_prod_right (f := fun (z : V × ℝ) (ξ : V) =>
      (Complex.exp ((↑(2 * π * ⟪ξ, z.1⟫) * Complex.I))) •
        ((Real.exp (-(tau μ ξ * z.2)) : ℂ) * 𝓕 g ξ)) ?_
  refine Continuous.stronglyMeasurable ?_
  have := (𝓕 g).continuous
  simp only [Function.uncurry_def]
  fun_prop

/-- Parseval's formula for the Poisson operator. -/
theorem integral_poisson_mul_conj (μ : ℝ) (g h : 𝓢(V, ℂ)) {y : ℝ} (hy : 0 ≤ y) :
    ∫ x, poisson μ g y x * conj (h x)
      = ∫ ξ, (Real.exp (-(tau μ ξ * y)) : ℂ) * 𝓕 g ξ * conj (𝓕 h ξ) := by
  set F : V → ℂ := fun ξ => (Real.exp (-(tau μ ξ * y)) : ℂ) * 𝓕 g ξ with hF
  have hk : Integrable (fun x : V => conj (h (-x))) :=
    (h.integrable.comp_neg).norm.mono' (by
      exact (Complex.continuous_conj.comp (h.continuous.comp continuous_neg)).aestronglyMeasurable)
      (ae_of_all _ fun x => by simp)
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
    (μ := volume) (ν := volume)
    Real.continuous_fourierChar (by exact continuous_inner) (integrable_poisson_symbol μ g hy) hk
  have h1 : ∫ x, poisson μ g y x * conj (h x) = ∫ x, 𝓕 F x * conj (h (-x)) := by
    rw [← integral_neg_eq_self (fun x => 𝓕 F x * conj (h (-x)))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [poisson, fourierInv_eq_fourier_neg, hF]
  rw [h1]
  refine key.trans (integral_congr_ae (ae_of_all _ fun ξ => ?_))
  have h2 : VectorFourier.fourierIntegral 𝐞 volume (innerₗ V).flip (fun x : V => conj (h (-x))) ξ
      = conj (𝓕 h ξ) := by
    rw [SchwartzMap.fourier_coe, fourier_eq', ← integral_conj,
      ← integral_neg_eq_self (fun v => conj _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [LinearMap.flip_apply, innerₗ_apply_apply, Circle.smul_def, Real.fourierChar_apply,
      smul_eq_mul, map_mul, ← Complex.exp_conj]
    congr 2
    simp [real_inner_comm]
    exact Or.inl (map_ofNat (starRingEnd ℂ) 2).symm
  simp only [h2, smul_eq_mul]

/-- The mixed norm `L^ρ((0, ∞); L^p(V))`. -/
def mixedNorm (ρ p : ℝ≥0∞) (u : ℝ → V → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun y => eLpNorm (u y) p volume) ρ (volume.restrict (Ioi 0))

/-- The norm of `L^p(V × (0, ∞))`. -/
def halfSpaceNorm (p : ℝ≥0∞) (u : ℝ → V → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun z : V × ℝ => u z.2 z.1) p (volume.prod (volume.restrict (Ioi 0)))

theorem aemeasurable_eLpNorm_poisson (μ : ℝ) (g : 𝓢(V, ℂ)) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) :
    AEMeasurable (fun y => eLpNorm (poisson μ g y) p volume) (volume.restrict (Ioi 0)) := by
  have hm := (stronglyMeasurable_poisson μ g).measurable
  have : Measurable fun y : ℝ => (∫⁻ x : V, ‖poisson μ g y x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
    refine Measurable.pow_const ?_ _
    exact Measurable.lintegral_prod_left' (f := fun z : V × ℝ => ‖poisson μ g z.2 z.1‖ₑ ^ p.toReal)
      (hm.eNorm.pow_const _)
  refine ⟨_, this, (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_)⟩
  exact eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp'
    (continuous_poisson μ g (le_of_lt hy)).aestronglyMeasurable

/-- For `ρ = p` the mixed norm is the norm of `L^p` of the half-space. -/
theorem mixedNorm_self (μ : ℝ) (g : 𝓢(V, ℂ)) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) :
    mixedNorm p p (poisson μ g) = halfSpaceNorm p (poisson μ g) := by
  have hm := stronglyMeasurable_poisson μ g
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  rw [mixedNorm, halfSpaceNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp'
      (aemeasurable_eLpNorm_poisson μ g hp hp').aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp' hm.aestronglyMeasurable,
    lintegral_prod_symm _ (hm.measurable.eNorm.pow_const _).aemeasurable]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  simp only [eNorm_eq_self]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp'
    (continuous_poisson μ g (le_of_lt hy)).aestronglyMeasurable, ← ENNReal.rpow_mul,
    one_div_mul_cancel hpos.ne', ENNReal.rpow_one]

end PoissonBesovDichotomy
