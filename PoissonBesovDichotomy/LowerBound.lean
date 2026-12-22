import PoissonBesovDichotomy.Packets

/-!
# Lower bounds for the Poisson extension of trains of wave packets

For `M ≤ log₂ μ` the `M` packets of a train are damped by the same factor `exp (-τ y)`, comparable
to one for `y ≤ 1/μ`. By duality the `L^p` norm of the extension at height `y` is at least a constant
times `M^(max (1/2, 1/p))`.
-/

noncomputable section

open MeasureTheory Real FourierTransform SchwartzMap ENNReal Set Filter
open scoped Topology RealInnerProductSpace ComplexConjugate

namespace PoissonBesovDichotomy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem integrable_pairing (μ : ℝ) (g h : 𝓢(V, ℂ)) {y : ℝ} (hy : 0 ≤ y) :
    Integrable fun ξ : V => (Real.exp (-(tau μ ξ * y)) : ℂ) * 𝓕 g ξ * conj (𝓕 h ξ) := by
  have h1 := integrable_poisson_symbol μ g hy
  refine (h1.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 (𝓕 h))).mono'
    (h1.aestronglyMeasurable.mul
      (Complex.continuous_conj.comp (𝓕 h).continuous).aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, RCLike.norm_conj, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_le_seminorm ℝ (𝓕 h) ξ) (norm_nonneg _)

/-- A lower bound for the `L^p` norm of the Poisson extension by duality. -/
theorem pairing_lower {p p' : ℝ≥0∞} [ENNReal.HolderConjugate p p'] (μ : ℝ) (g h : 𝓢(V, ℂ)) {y : ℝ}
    (hy : 0 ≤ y) {Φ : V → ℝ} (hΦ : Integrable Φ)
    (h1 : ∀ ξ, Φ ξ ≤ ((Real.exp (-(tau μ ξ * y)) : ℂ) * 𝓕 g ξ * conj (𝓕 h ξ)).re) :
    ENNReal.ofReal (∫ ξ, Φ ξ) ≤ eLpNorm (poisson μ g y) p volume * eLpNorm h p' volume := by
  have hi := integrable_pairing μ g h hy
  have hm := (continuous_poisson μ g hy).aestronglyMeasurable (μ := (volume : Measure V))
  have hc : AEStronglyMeasurable (fun x => conj (h x)) (volume : Measure V) :=
    (Complex.continuous_conj.comp h.continuous).aestronglyMeasurable
  have h2 : ∫ ξ, Φ ξ ≤ ‖∫ x, poisson μ g y x * conj (h x)‖ := by
    rw [integral_poisson_mul_conj μ g h hy]
    refine (integral_mono hΦ hi.re h1).trans ?_
    exact (le_of_eq (integral_re hi)).trans (Complex.re_le_norm _)
  calc ENNReal.ofReal (∫ ξ, Φ ξ) ≤ ENNReal.ofReal ‖∫ x, poisson μ g y x * conj (h x)‖ :=
        ENNReal.ofReal_le_ofReal h2
    _ = ‖∫ x, poisson μ g y x * conj (h x)‖ₑ := ofReal_norm _
    _ ≤ ∫⁻ x, ‖poisson μ g y x * conj (h x)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (poisson μ g y • fun x => conj (h x)) 1 volume :=
        (eLpNorm_one_eq_lintegral_eNorm (hm.mul hc)).symm
    _ ≤ eLpNorm (poisson μ g y) p volume * eLpNorm (fun x => conj (h x)) p' volume :=
        eLpNorm_smul_le_mul_eLpNorm hm hc
    _ = _ := by
        congr 1
        exact eLpNorm_congr_norm_ae hc h.continuous.aestronglyMeasurable
          (ae_of_all _ fun x => by simp)

omit [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- For frequencies up to `μ` and heights up to `1/μ` the symbol is bounded below. -/
theorem tau_mul_le {μ y : ℝ} (hμ : 1 ≤ μ) (hy0 : 0 ≤ y) (hy : y ≤ μ⁻¹) {ξ : V} (hξ : ‖ξ‖ ≤ μ) :
    tau μ ξ * y ≤ 7 := by
  have h1 : tau μ ξ ≤ 7 * μ := by
    rw [tau, Real.sqrt_le_left (by positivity)]
    have hπ := Real.pi_lt_d2
    have hπ0 := Real.pi_pos
    have h2 : (2 * π * ‖ξ‖) ^ 2 ≤ (6.3 * μ) ^ 2 := by
      have : 2 * π * ‖ξ‖ ≤ 6.3 * μ := by
        have := mul_le_mul (by linarith : 2 * π ≤ 6.3) hξ (norm_nonneg _) (by norm_num)
        exact this
      exact pow_le_pow_left₀ (by positivity) this 2
    nlinarith
  calc tau μ ξ * y ≤ 7 * μ * μ⁻¹ := mul_le_mul h1 hy hy0 (by positivity)
    _ = 7 := by field_simp

/-- The passage from the duality estimate to the lower bound. -/
theorem lower_of_duality {N : ℝ≥0∞} {a D β : ℝ} (ha : 0 < a) (hD : 0 < D) {M : ℕ} (hM : 1 ≤ M)
    (h : ENNReal.ofReal (a * M) ≤ N * ENNReal.ofReal (D * (M : ℝ) ^ β)) :
    ENNReal.ofReal (a / D * (M : ℝ) ^ (1 - β)) ≤ N := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : a / D * (M : ℝ) ^ (1 - β) = a * M / (D * (M : ℝ) ^ β) := by
    rw [Real.rpow_sub hM0, Real.rpow_one]; field_simp
  rw [h1, ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.div_le_of_le_mul h

/-! ### Separated packets -/

theorem exists_sum_le : ∃ A : ℝ, 0 < A ∧ ∀ (t : ℝ) (s : Finset ℕ),
    ∑ k ∈ s, ((1 + |t - k|) ^ 2)⁻¹ ≤ A := by
  let f : ℤ → ℝ := fun n => ((1 + |(n : ℝ)|) ^ 2)⁻¹
  have h0 : Summable fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (one_lt_two : 1 < 2))
    refine this.congr fun n => ?_
    push_cast; ring_nf
  have hf : Summable f := by
    refine Summable.of_nat_of_neg ?_ ?_
    · refine h0.congr fun n => ?_
      simp [f]
    · refine h0.congr fun n => ?_
      simp [f]
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  refine ⟨4 * ∑' n, f n, ?_, fun t s => ?_⟩
  · have : f 0 ≤ ∑' n, f n := hf.le_tsum 0 fun n _ => hf0 n
    have h1 : f 0 = 1 := by simp [f]
    linarith
  · set m := ⌊t⌋ with hm
    have h1 : ∀ k : ℕ, ((1 + |t - k|) ^ 2)⁻¹ ≤ 4 * f ((k : ℤ) - m) := by
      intro k
      have h2 : |((k : ℤ) - m : ℤ)| ≤ |t - k| + 1 := by
        push_cast
        have a := Int.floor_le t
        have b := Int.lt_floor_add_one t
        rw [← hm] at a b
        rw [abs_le]
        constructor
        · have := le_abs_self (t - k); linarith
        · have := le_abs_self (t - k)
          have := neg_abs_le (t - k)
          linarith
      simp only [f]
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : 1 + |(((k : ℤ) - m : ℤ) : ℝ)| ≤ 2 * (1 + |t - k|) := by
        have := abs_nonneg (t - k)
        rw [← Int.cast_abs]
        linarith
      have := pow_le_pow_left₀ (by positivity) h3 2
      nlinarith
    calc ∑ k ∈ s, ((1 + |t - k|) ^ 2)⁻¹ ≤ ∑ k ∈ s, 4 * f ((k : ℤ) - m) :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = 4 * ∑ n ∈ s.map Nat.castEmbedding, f (n - m) := by
          rw [Finset.sum_map, Finset.mul_sum]; rfl
      _ ≤ 4 * ∑' n : ℤ, f (n - m) := by
          have : Summable fun n : ℤ => f (n - m) := (Equiv.subRight m).summable_iff.2 hf
          gcongr
          exact this.sum_le_tsum _ fun n _ => hf0 _
      _ = 4 * ∑' n, f n := congrArg (4 * ·) ((Equiv.subRight m).tsum_eq f)

theorem exists_profile_decay : ∃ C : ℝ, 0 < C ∧ ∀ x : V, ‖profile V x‖ ≤ C * ((1 + ‖x‖) ^ 2)⁻¹ := by
  obtain ⟨C0, h0⟩ := (profile V).decay 0 0
  obtain ⟨C2, h2⟩ := (profile V).decay 2 0
  refine ⟨2 * (|C0| + |C2|) + 1, by positivity, fun x => ?_⟩
  have a := h0.2 x
  have b := h2.2 x
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul] at a b
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have c := le_abs_self C0
  have d := le_abs_self C2
  have e := norm_nonneg (profile V x)
  nlinarith [mul_nonneg e (sq_nonneg (1 - ‖x‖))]

/-- Separated packets have bounded overlap. -/
theorem exists_train_bound {e : V} (he : ‖e‖ = 1) : ∃ A : ℝ, 0 < A ∧ ∀ (M : ℕ) (x : V),
    ∑ k ∈ Finset.Icc 1 M, ‖profile V (x - (k : ℝ) • e)‖ ≤ A := by
  obtain ⟨C, hC, h1⟩ := exists_profile_decay (V := V)
  obtain ⟨A, hA, h2⟩ := exists_sum_le
  refine ⟨C * A, by positivity, fun M x => ?_⟩
  calc ∑ k ∈ Finset.Icc 1 M, ‖profile V (x - (k : ℝ) • e)‖
      ≤ ∑ k ∈ Finset.Icc 1 M, C * ((1 + |⟪x, e⟫ - k|) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun k _ => (h1 _).trans ?_
        have h3 : |⟪x, e⟫ - k| ≤ ‖x - (k : ℝ) • e‖ := by
          have := abs_real_inner_le_norm (x - (k : ℝ) • e) e
          rwa [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
            mul_one, conj_trivial] at this
        gcongr
    _ = C * ∑ k ∈ Finset.Icc 1 M, ((1 + |⟪x, e⟫ - k|) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ C * A := mul_le_mul_of_nonneg_left (h2 _ _) hC.le

/-- The dual norm of a train of separated packets. -/
theorem exists_dual_bound_separated {e : V} (he : ‖e‖ = 1) {r : ℝ≥0∞} (hr : 1 ≤ r) (hr' : r ≠ ∞) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℕ, eLpNorm (train e (fun k => (k : ℝ) • e) M) r volume
      ≤ ENNReal.ofReal (D * (M : ℝ) ^ (1 / r.toReal)) := by
  obtain ⟨A, hA, h1⟩ := exists_train_bound he
  have hr0 : r ≠ 0 := (lt_of_lt_of_le one_pos hr).ne'
  have hpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr'
  have hr1 : 1 ≤ r.toReal := by simpa using (ENNReal.toReal_le_toReal one_ne_top hr').2 hr
  set I : ℝ := (eLpNorm (profile V) 1 volume).toReal with hI
  have hIf : eLpNorm (profile V) 1 volume = ENNReal.ofReal I :=
    (ENNReal.ofReal_toReal ((profile V).memLp 1).eLpNorm_ne_top).symm
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  refine ⟨(A ^ (r.toReal - 1) * (I + 1)) ^ (1 / r.toReal), by positivity, fun M => ?_⟩
  set u := train e (fun k => (k : ℝ) • e) M with hu
  have h2 : ∀ x, ‖u x‖ₑ ≤ ∑ k ∈ Finset.Icc 1 M, ‖profile V (x - (k : ℝ) • e)‖ₑ := fun x => by
    rw [hu, train, SchwartzMap.sum_apply]
    refine (eNorm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [← ofReal_norm, norm_packet, ofReal_norm]
  have h3 : ∀ x, ∑ k ∈ Finset.Icc 1 M, ‖profile V (x - (k : ℝ) • e)‖ₑ ≤ ENNReal.ofReal A := by
    intro x
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
    exact ENNReal.ofReal_le_ofReal (h1 M x)
  have h4 : ∫⁻ x, ‖u x‖ₑ ^ r.toReal ≤ ENNReal.ofReal (A ^ (r.toReal - 1) * (I + 1) * M) := by
    calc ∫⁻ x, ‖u x‖ₑ ^ r.toReal
        ≤ ∫⁻ x, ENNReal.ofReal A ^ (r.toReal - 1) *
          ∑ k ∈ Finset.Icc 1 M, ‖profile V (x - (k : ℝ) • e)‖ₑ := by
          refine lintegral_mono fun x => ?_
          calc ‖u x‖ₑ ^ r.toReal = ‖u x‖ₑ ^ (r.toReal - 1 + 1) := by ring_nf
            _ = ‖u x‖ₑ ^ (r.toReal - 1) * ‖u x‖ₑ := by
              rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
            _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow ((h2 x).trans (h3 x)) (by linarith)) (h2 x)
      _ = ENNReal.ofReal A ^ (r.toReal - 1) * (M * ENNReal.ofReal I) := by
          have h5 := lintegral_finsetSum (μ := (volume : Measure V)) (Finset.Icc 1 M)
            (f := fun (k : ℕ) (x : V) => ‖profile V (x - (k : ℝ) • e)‖ₑ)
            fun k _ => ((profile V).continuous.comp (by fun_prop)).measurable.eNorm
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ofReal_ne_top), h5]
          simp_rw [lintegral_sub_right_eq_self (fun x : V => ‖profile V x‖ₑ)]
          rw [← hIf, eLpNorm_one_eq_lintegral_eNorm (profile V).continuous.aestronglyMeasurable]
          simp
      _ = ENNReal.ofReal (A ^ (r.toReal - 1) * (M * I)) := by
          rw [ENNReal.ofReal_rpow_of_pos hA, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : (0 : ℝ) ≤ M := by positivity
          nlinarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr' u.continuous.aestronglyMeasurable]
  refine (ENNReal.rpow_le_rpow h4 (by positivity)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]

/-- The pairing of the extension of a train with the train. -/
theorem separated_lower {p p' : ℝ≥0∞} [ENNReal.HolderConjugate p p'] {e : V} (he : ‖e‖ = 1)
    (z : ℕ → V) {M : ℕ} {μ y : ℝ} (hμ : 2 ^ M ≤ μ) (hy0 : 0 ≤ y) (hy : y ≤ μ⁻¹) :
    ENNReal.ofReal (Real.exp (-7) * energy V * M)
      ≤ eLpNorm (poisson μ (train e z M) y) p volume * eLpNorm (train e z M) p' volume := by
  have hμ1 : 1 ≤ μ := (one_le_pow₀ one_le_two).trans hμ
  have hi : Integrable fun ξ => ‖𝓕 (train e z M) ξ‖ ^ 2 := by
    simp_rw [norm_sq_fourier_train he]
    exact integrable_finsetSum _ fun k _ => integrable_bump_sq _
  have h := pairing_lower (p := p) (p' := p') μ (train e z M) (train e z M) hy0
    (hi.const_mul (Real.exp (-7))) fun ξ => ?_
  · rw [integral_const_mul, integral_norm_sq_fourier_train he] at h
    convert h using 2
    ring
  · rw [mul_assoc, Complex.mul_conj, Complex.re_ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
    by_cases h0 : 𝓕 (train e z M) ξ = 0
    · simp [h0]
    · gcongr
      exact tau_mul_le hμ1 hy0 hy ((norm_le_of_fourier_train_ne he z M h0).trans hμ)

/-! ### Packets at the same position -/

variable (V) in
/-- The convolution of the bump with itself, as a Schwartz function. -/
def bumpConv : 𝓢(V, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (packetHat (0 : V) 0) (packetHat 0 0)

omit [MeasurableSpace V] [BorelSpace V] in
theorem packetHatFun_zero (c ξ : V) : packetHatFun c 0 ξ = ((bump V (ξ - c) : ℝ) : ℂ) := by
  simp [packetHatFun]

/-- The convolution of the bump with itself. -/
def selfConv (ζ : V) : ℝ := ∫ η : V, bump V η * bump V (ζ - η)

theorem bumpConv_apply (ζ : V) : bumpConv V ζ = (selfConv ζ : ℂ) := by
  rw [bumpConv, SchwartzMap.convolution_apply, MeasureTheory.convolution_def, selfConv,
    ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  change packetHatFun 0 0 η * packetHatFun 0 0 (ζ - η) = _
  rw [packetHatFun_zero, packetHatFun_zero, sub_zero, sub_zero]
  exact (Complex.ofReal_mul _ _).symm

theorem continuous_selfConv : Continuous (selfConv (V := V)) := by
  have : (selfConv (V := V)) = fun ζ => (bumpConv V ζ).re := by
    ext ζ; rw [bumpConv_apply, Complex.ofReal_re]
  rw [this]
  exact Complex.continuous_re.comp (bumpConv V).continuous

theorem selfConv_nonneg (ζ : V) : 0 ≤ selfConv ζ :=
  integral_nonneg fun _ => mul_nonneg (bump V).nonneg (bump V).nonneg

theorem selfConv_zero : selfConv (0 : V) = energy V := by
  rw [selfConv, energy]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [zero_sub, (bump V).neg, sq]

variable (V) in
/-- The triple convolution of the bump at the origin. -/
def tripleEnergy : ℝ := ∫ ξ : V, bump V ξ * selfConv ξ

theorem integrable_bump_mul_selfConv (c : V) :
    Integrable fun ξ : V => bump V (ξ - c) * selfConv (ξ - c) := by
  have h : Integrable fun ξ : V => bump V ξ * selfConv ξ :=
    ((bump V).continuous.mul continuous_selfConv).integrable_of_hasCompactSupport
      (bump V).hasCompactSupport.mul_right
  exact h.comp_sub_right c

theorem tripleEnergy_pos : 0 < tripleEnergy V := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (0 : V)) ?_ ?_ ?_ ?_
  · exact (bump V).continuous.mul continuous_selfConv
  · exact (bump V).hasCompactSupport.mul_right
  · exact fun ξ => mul_nonneg (bump V).nonneg (selfConv_nonneg ξ)
  · have : bump V 0 = 1 := (bump V).one_of_mem_closedBall (by simp [bump])
    rw [this, one_mul, selfConv_zero]
    exact energy_pos.ne'

/-- The product of the profile and a train, defined by its Fourier transform. -/
def localTrain (e : V) (M : ℕ) : 𝓢(V, ℂ) :=
  𝓕⁻ (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (packetHat (0 : V) 0)
    (𝓕 (train e (fun _ => 0) M)))

theorem localTrain_apply (e : V) (M : ℕ) (x : V) :
    localTrain e M x = profile V x * train e (fun _ => 0) M x := by
  have hinv : ∀ f : 𝓢(V, ℂ), 𝓕⁻ f x = 𝓕 f (-x) := fun f => by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, fourierInv_eq_fourier_neg]
  have h : train e (fun _ => 0) M x = 𝓕⁻ (𝓕 (train e (fun _ => 0) M)) x := by simp
  rw [localTrain, hinv, SchwartzMap.fourier_convolution, h, hinv, profile, packet, hinv]
  rfl

theorem fourier_localTrain (e : V) (M : ℕ) (ξ : V) :
    𝓕 (localTrain e M) ξ = ((∑ k ∈ Finset.Icc 1 M, selfConv (ξ - freq e k) : ℝ) : ℂ) := by
  rw [localTrain, fourier_fourierInv_eq, SchwartzMap.convolution_apply,
    MeasureTheory.convolution_def, Complex.ofReal_sum]
  simp_rw [← bumpConv_apply, bumpConv, SchwartzMap.convolution_apply,
    MeasureTheory.convolution_def]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [ContinuousLinearMap.mul_apply']
    rw [fourier_train, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    change _ = packetHatFun 0 0 (ξ - freq e k - η)
    rw [packetHatFun_zero, packetHatFun_zero, sub_zero, sub_right_comm]
  · intro k _
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (packetHat (0 : V) 0).continuous.mul
        ((packetHat (0 : V) 0).continuous.comp (by fun_prop))
    · exact (packetHatFun_hasCompactSupport (0 : V) 0).mul_right

/-- The pairing of the extension of a train at a single position with the localised train. -/
theorem local_lower {p p' : ℝ≥0∞} [ENNReal.HolderConjugate p p'] {e : V} (he : ‖e‖ = 1)
    {M : ℕ} {μ y : ℝ} (hμ : 2 ^ M ≤ μ) (hy0 : 0 ≤ y) (hy : y ≤ μ⁻¹) :
    ENNReal.ofReal (Real.exp (-7) * tripleEnergy V * M)
      ≤ eLpNorm (poisson μ (train e (fun _ => 0) M) y) p volume *
        eLpNorm (localTrain e M) p' volume := by
  have hμ1 : 1 ≤ μ := (one_le_pow₀ one_le_two).trans hμ
  have hi : Integrable fun ξ : V =>
      ∑ k ∈ Finset.Icc 1 M, bump V (ξ - freq e k) * selfConv (ξ - freq e k) :=
    integrable_finsetSum _ fun k _ => integrable_bump_mul_selfConv _
  have h := pairing_lower (p := p) (p' := p') μ (train e (fun _ => 0) M) (localTrain e M) hy0
    (hi.const_mul (Real.exp (-7))) fun ξ => ?_
  · rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_bump_mul_selfConv _] at h
    simp_rw [integral_sub_right_eq_self (fun ξ : V => bump V ξ * selfConv ξ)] at h
    convert h using 2
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, tripleEnergy]
    ring
  · set S : ℝ := ∑ k ∈ Finset.Icc 1 M, bump V (ξ - freq e k) with hS
    set R : ℝ := ∑ k ∈ Finset.Icc 1 M, selfConv (ξ - freq e k) with hR
    have h1 : 𝓕 (train e (fun _ => 0) M) ξ = (S : ℂ) := by
      rw [fourier_train, hS, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ => packetHatFun_zero _ _
    rw [fourier_localTrain, h1, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_assoc]
    have hb : ∀ k, 0 ≤ bump V (ξ - freq e k) := fun k => (bump V).nonneg
    have hs : ∀ k, 0 ≤ selfConv (ξ - freq e k) := fun k => selfConv_nonneg _
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => hb k
    have hR0 : 0 ≤ R := Finset.sum_nonneg fun k _ => hs k
    have h2 : ∑ k ∈ Finset.Icc 1 M, bump V (ξ - freq e k) * selfConv (ξ - freq e k) ≤ S * R := by
      rw [hS, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hb k)
      exact Finset.single_le_sum (f := fun k => selfConv (ξ - freq e k)) (fun k _ => hs k) hk
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)).trans ?_
    by_cases h0 : S = 0
    · simp [h0]
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (mul_nonneg hS0 hR0)
      refine tau_mul_le hμ1 hy0 hy
        ((norm_le_of_fourier_train_ne he (fun _ => 0) M (ξ := ξ) ?_).trans hμ)
      rw [h1]
      exact_mod_cast h0

/-- The dual norm of the localised train. -/
theorem exists_dual_bound_local {e : V} (he : ‖e‖ = 1) {r : ℝ≥0∞} (hr : r ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℕ, eLpNorm (localTrain e M) r volume
      ≤ ENNReal.ofReal (D * (M : ℝ) ^ (1 / 2 : ℝ)) := by
  set s : ℝ≥0∞ := (r⁻¹ - 2⁻¹)⁻¹ with hs
  haveI : ENNReal.HolderTriple s 2 r := ⟨by
    rw [hs, inv_inv, tsub_add_cancel_of_le (ENNReal.inv_le_inv.2 hr)]⟩
  set I : ℝ := (eLpNorm (profile V) s volume).toReal with hI
  have hIf : eLpNorm (profile V) s volume = ENNReal.ofReal I :=
    (ENNReal.ofReal_toReal ((profile V).memLp s).eLpNorm_ne_top).symm
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  have hE := energy_pos (V := V)
  refine ⟨(I + 1) * √(energy V), by positivity, fun M => ?_⟩
  have h1 : (localTrain e M : V → ℂ) = (profile V : V → ℂ) • (train e (fun _ => 0) M : V → ℂ) := by
    ext x; exact localTrain_apply e M x
  rw [h1]
  refine (eLpNorm_smul_le_mul_eLpNorm (p := s) (q := 2) (profile V).continuous.aestronglyMeasurable
    (train e (fun _ => 0) M).continuous.aestronglyMeasurable).trans ?_
  rw [hIf, eLpNorm_two_train he, ← ENNReal.ofReal_mul hI0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow]
  have : 0 ≤ √(M : ℝ) * √(energy V) := by positivity
  nlinarith

/-! ### The lower bound -/

/-- For every `1 < p < ∞` there are trains whose Poisson extensions have, at all heights
`y ≤ 1/μ`, an `L^p` norm of order at least `M^(max (1/2, 1/p))`, for all `M ≤ log₂ μ`. -/
theorem train_lower {e : V} (he : ‖e‖ = 1) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    ∃ c : ℝ, 0 < c ∧ ∃ z : ℕ → V, ∀ M : ℕ, 1 ≤ M → ∀ μ : ℝ, 2 ^ M ≤ μ → ∀ y ∈ Ioc 0 μ⁻¹,
      ENNReal.ofReal (c * (M : ℝ) ^ max (1 / 2) (1 / p.toReal))
        ≤ eLpNorm (poisson μ (train e z M) y) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  set p' : ℝ≥0∞ := (1 - p⁻¹)⁻¹ with hp'def
  have hpinv : p⁻¹ < 1 := ENNReal.inv_lt_one.2 hp
  have hsum : p⁻¹ + p'⁻¹ = 1 := by rw [hp'def, inv_inv, add_tsub_cancel_of_le hpinv.le]
  haveI : ENNReal.HolderConjugate p p' := ⟨by rw [hsum, inv_one]⟩
  have hp'1 : 1 ≤ p' := by
    rw [hp'def, ENNReal.one_le_inv]; exact tsub_le_self
  have hp't : p' ≠ ∞ := by
    rw [hp'def, ENNReal.inv_ne_top]; exact (tsub_pos_of_lt hpinv).ne'
  have hp'0 : p' ≠ 0 := (lt_of_lt_of_le one_pos hp'1).ne'
  have hreal : 1 - 1 / p'.toReal = 1 / p.toReal := by
    have h := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp0) (ENNReal.inv_ne_top.2 hp'0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h
    rw [one_div, one_div]; linarith
  rcases le_total p 2 with h2 | h2
  · -- separated packets
    have hmax : max (1 / 2) (1 / p.toReal) = 1 - 1 / p'.toReal := by
      rw [hreal]
      refine max_eq_right (one_div_le_one_div_of_le hpos ?_)
      simpa using (ENNReal.toReal_le_toReal hp' ofNat_ne_top).2 h2
    obtain ⟨D, hD, hd⟩ := exists_dual_bound_separated he hp'1 hp't
    refine ⟨Real.exp (-7) * energy V / D, by have := energy_pos (V := V); positivity,
      fun k => (k : ℝ) • e, fun M hM μ hμ y hy => ?_⟩
    rw [hmax]
    refine lower_of_duality (by have := energy_pos (V := V); positivity) hD hM ?_
    exact (separated_lower (p := p) (p' := p') he _ hμ hy.1.le hy.2).trans
      (mul_le_mul_right (hd M) _)
  · -- packets at a single position
    have hp'2 : p' ≤ 2 := by
      rw [← ENNReal.inv_le_inv, hp'def, inv_inv]
      refine ENNReal.le_sub_of_add_le_left (ENNReal.inv_ne_top.2 hp0) ?_
      calc p⁻¹ + 2⁻¹ ≤ 2⁻¹ + 2⁻¹ := by gcongr
        _ = 1 := ENNReal.inv_two_add_inv_two
    have hmax : max (1 / 2) (1 / p.toReal) = 1 - 1 / 2 := by
      rw [max_eq_left]
      · norm_num
      · refine one_div_le_one_div_of_le two_pos ?_
        simpa using (ENNReal.toReal_le_toReal ofNat_ne_top hp').2 h2
    obtain ⟨D, hD, hd⟩ := exists_dual_bound_local he hp'2
    refine ⟨Real.exp (-7) * tripleEnergy V / D, by have := tripleEnergy_pos (V := V); positivity,
      fun _ => 0, fun M hM μ hμ y hy => ?_⟩
    rw [hmax]
    refine lower_of_duality (by have := tripleEnergy_pos (V := V); positivity) hD hM ?_
    exact (local_lower (p := p) (p' := p') he hμ hy.1.le hy.2).trans (mul_le_mul_right (hd M) _)

end PoissonBesovDichotomy
