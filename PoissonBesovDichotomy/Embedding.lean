import PoissonBesovDichotomy.Besov

/-!
# Elementary embeddings of Besov spaces into `L^p`

`‖g‖_p ≤ C ‖g‖_{B^s_{p,q}}` if `s > 0`, if `s = 0` and `q = 1`, and, by Plancherel's theorem, if
`s = 0`, `p = 2` and `q ≤ 2`.
-/

noncomputable section

open MeasureTheory Real FourierTransform SchwartzMap ENNReal Set Filter
open scoped Topology RealInnerProductSpace ComplexConjugate

namespace PoissonBesovDichotomy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Plancherel's theorem for Schwartz functions, in terms of `eLpNorm`. -/
theorem eLpNorm_fourier_two (f : 𝓢(V, ℂ)) :
    eLpNorm (𝓕 f : 𝓢(V, ℂ)) 2 volume = eLpNorm f 2 volume := by
  have h := SchwartzMap.norm_fourier_toL2_eq f
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at h
  have a := MemLp.eLpNorm_ne_top ((𝓕 f : 𝓢(V, ℂ)).memLp 2 volume)
  have b := MemLp.eLpNorm_ne_top (f.memLp 2 volume)
  rw [← ENNReal.toReal_eq_toReal_iff' a b]
  exact h

theorem lintegral_eNorm_sq_fourier (f : 𝓢(V, ℂ)) :
    ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ (2 : ℝ) = eLpNorm f 2 volume ^ (2 : ℝ) := by
  rw [← eLpNorm_fourier_two, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ofNat_ne_top
    (𝓕 f).continuous.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
  norm_num

namespace DyadicCutoff

variable (χ : DyadicCutoff V)

/-- The partial sums of the Littlewood–Paley decomposition. -/
def partialSum (n : ℕ) (g : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := ∑ k ∈ Finset.range (n + 1), χ.piece k g

theorem fourier_partialSum (n : ℕ) (g : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (χ.partialSum n g) ξ = (χ.dil n ξ : ℂ) * 𝓕 g ξ := by
  have : 𝓕 (χ.partialSum n g) = ∑ k ∈ Finset.range (n + 1), 𝓕 (χ.piece k g) :=
    map_sum (fourierCLM ℂ 𝓢(V, ℂ)) _ _
  rw [this, SchwartzMap.sum_apply, ← χ.sum_phi, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => χ.fourier_piece k g ξ

theorem fourierInv_fourier_apply (g : 𝓢(V, ℂ)) (x : V) :
    g x = ∫ ξ : V, Complex.exp ((↑(2 * π * ⟪ξ, x⟫) * Complex.I)) * 𝓕 g ξ := by
  have h : 𝓕⁻ (𝓕 g) = g := by simp
  conv_lhs => rw [← h, SchwartzMap.fourierInv_coe, fourierInv_eq']
  rfl

theorem tendsto_partialSum (g : 𝓢(V, ℂ)) (x : V) :
    Tendsto (fun n => χ.partialSum n g x) atTop (𝓝 (g x)) := by
  have hc := χ.dil_hasCompactSupport 0
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous (χ.dil_smooth 0).continuous
  have hC' : ∀ n ξ, ‖χ.dil n ξ‖ ≤ C := fun n ξ => by
    have := hC (((2 : ℝ) ^ n)⁻¹ • ξ)
    simpa [dil] using this
  rw [fourierInv_fourier_apply g x]
  refine Tendsto.congr (fun n => (fourierInv_fourier_apply (χ.partialSum n g) x).symm) ?_
  simp only [fourier_partialSum]
  refine tendsto_integral_of_dominated_convergence (fun ξ => C * ‖𝓕 g ξ‖) (fun n => ?_)
    ((𝓕 g).integrable.norm.const_mul C) (fun n => ae_of_all _ fun ξ => ?_) (ae_of_all _ fun ξ => ?_)
  · have h1 := (χ.dil_smooth n).continuous
    have h2 := (𝓕 g).continuous
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hC' n ξ) (norm_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖ξ‖ (one_lt_two)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [χ.dil_eq_one (hN.le.trans (pow_le_pow_right₀ one_le_two hn)), Complex.ofReal_one, one_mul]

/-- The triangle inequality for the Littlewood–Paley decomposition. -/
theorem eLpNorm_le_tsum (g : 𝓢(V, ℂ)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm g p volume ≤ ∑' k, eLpNorm (χ.piece k g) p volume := by
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => (χ.partialSum n g).continuous.aestronglyMeasurable) g
    g.continuous.aestronglyMeasurable (ae_of_all _ (χ.tendsto_partialSum g))).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ?_
  have : (χ.partialSum n g : V → ℂ) = ∑ k ∈ Finset.range (n + 1), (χ.piece k g : V → ℂ) := by
    ext x; simp [partialSum]
  rw [this]
  exact (eLpNorm_sum_le hp).trans (ENNReal.sum_le_tsum _)

theorem term_le_besovNorm (s : ℝ) (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : q ≠ 0) (g : 𝓢(V, ℂ)) (k : ℕ) :
    ENNReal.ofReal (2 ^ ((k : ℝ) * s)) * eLpNorm (χ.piece k g) p volume ≤ χ.besovNorm s p q g := by
  have := eNorm_le_eLpNorm_count
    (fun k : ℕ => ENNReal.ofReal (2 ^ ((k : ℝ) * s)) * eLpNorm (χ.piece k g) p volume) k hq
  simpa [besovNorm] using this

/-- `B^s_{p,q}(V)` is contained in `L^p(V)`, with an estimate, for `s > 0`. -/
theorem embedding_of_pos {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : NNReal, ∀ g : 𝓢(V, ℂ), eLpNorm g p volume ≤ C * χ.besovNorm s p q g := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le one_pos hq).ne'
  set r : ℝ≥0∞ := ENNReal.ofReal (2 ^ (-s)) with hr
  have hr1 : r < 1 := by
    rw [hr, ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsum : ∑' k : ℕ, r ^ k ≠ ∞ := by
    rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt hr1).ne'
  refine ⟨(∑' k : ℕ, r ^ k).toNNReal, fun g => (χ.eLpNorm_le_tsum g hp).trans ?_⟩
  rw [ENNReal.coe_toNNReal hsum, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun k => ?_
  have h1 : r ^ k * ENNReal.ofReal (2 ^ ((k : ℝ) * s)) = 1 := by
    rw [hr, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add two_pos]
    ring_nf
    simp
  calc eLpNorm (χ.piece k g) p volume
      = r ^ k * (ENNReal.ofReal (2 ^ ((k : ℝ) * s)) * eLpNorm (χ.piece k g) p volume) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ _ := mul_le_mul_right (χ.term_le_besovNorm s p hq0 g k) _

/-- `B^0_{p,1}(V)` is contained in `L^p(V)`. -/
theorem embedding_zero_one {p : ℝ≥0∞} (hp : 1 ≤ p) (g : 𝓢(V, ℂ)) :
    eLpNorm g p volume ≤ χ.besovNorm 0 p 1 g := by
  refine (χ.eLpNorm_le_tsum g hp).trans (le_of_eq ?_)
  rw [besovNorm, eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable _).aestronglyMeasurable, lintegral_count]
  simp

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- At every frequency two consecutive functions of the resolution add up to one. -/
theorem exists_phi_add (ξ : V) : ∃ j, χ.phi j ξ + χ.phi (j + 1) ξ = 1 := by
  by_cases h : ‖ξ‖ ≤ 1
  · refine ⟨0, ?_⟩
    simp only [phi]
    rw [χ.dil_eq_one (k := 0 + 1) (h.trans (by norm_num))]
    ring
  · have hex : ∃ n : ℕ, ‖ξ‖ ≤ 2 ^ n := by
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖ξ‖ (one_lt_two)
      exact ⟨N, hN.le⟩
    classical
    set n := Nat.find hex with hn
    have h1 : ‖ξ‖ ≤ 2 ^ n := Nat.find_spec hex
    have h0 : n ≠ 0 := fun h0 => h (by simpa [h0] using h1)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have h2 : ¬ ‖ξ‖ ≤ 2 ^ m := Nat.find_min hex (by omega)
    refine ⟨m, ?_⟩
    rw [hm] at h1
    cases m with
    | zero =>
      simp only [phi]
      rw [χ.dil_eq_one (k := 0 + 1) h1]
      ring
    | succ m =>
      simp only [phi]
      rw [χ.dil_eq_one h1, χ.dil_eq_zero (k := m) (by
        have : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
        have h3 := not_le.1 h2
        have : (0 : ℝ) < 2 ^ m := by positivity
        linarith)]
      ring

/-- The Littlewood–Paley inequality in `L²`. -/
theorem eLpNorm_two_sq_le (g : 𝓢(V, ℂ)) :
    eLpNorm g 2 volume ^ (2 : ℝ) ≤ 2 * ∑' k, eLpNorm (χ.piece k g) 2 volume ^ (2 : ℝ) := by
  have hm : ∀ k, Measurable fun ξ => ‖𝓕 (χ.piece k g) ξ‖ₑ ^ (2 : ℝ) := fun k =>
    (𝓕 (χ.piece k g)).continuous.measurable.eNorm.pow_const _
  simp_rw [← lintegral_eNorm_sq_fourier]
  rw [← lintegral_tsum fun k => (hm k).aemeasurable,
    ← lintegral_const_mul' _ _ ofNat_ne_top]
  refine lintegral_mono fun ξ => ?_
  obtain ⟨j, hj⟩ := χ.exists_phi_add ξ
  have key : ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) ≤ 2 * (‖𝓕 (χ.piece j g) ξ‖ₑ ^ (2 : ℝ) +
      ‖𝓕 (χ.piece (j + 1) g) ξ‖ₑ ^ (2 : ℝ)) := by
    simp only [fourier_piece, ENNReal.rpow_ofNat, ← ofReal_norm]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
      h2, ← ENNReal.ofReal_mul two_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have h3 : 1 ≤ 2 * (χ.phi j ξ ^ 2 + χ.phi (j + 1) ξ ^ 2) := by
      nlinarith [sq_nonneg (χ.phi j ξ - χ.phi (j + 1) ξ)]
    nlinarith [sq_nonneg ‖𝓕 g ξ‖]
  refine key.trans (mul_le_mul_right ?_ _)
  have := ENNReal.sum_le_tsum (f := fun k => ‖𝓕 (χ.piece k g) ξ‖ₑ ^ (2 : ℝ)) {j, j + 1}
  rwa [Finset.sum_pair (by omega)] at this

theorem tsum_sq_le_besovNorm (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : 1 ≤ q) (hq2 : q ≤ 2) (g : 𝓢(V, ℂ)) :
    ∑' k, eLpNorm (χ.piece k g) p volume ^ (2 : ℝ) ≤ χ.besovNorm 0 p q g ^ (2 : ℝ) := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le one_pos hq).ne'
  have hqt : q ≠ ∞ := (lt_of_le_of_lt hq2 ofNat_lt_top).ne
  have hpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have h2 : q.toReal ≤ 2 := by simpa using (ENNReal.toReal_le_toReal hqt ofNat_ne_top).2 hq2
  set N := χ.besovNorm 0 p q g with hN
  have ha : ∀ k, eLpNorm (χ.piece k g) p volume ≤ N := fun k => by
    simpa using χ.term_le_besovNorm 0 p hq0 g k
  have hNq : ∑' k, eLpNorm (χ.piece k g) p volume ^ q.toReal = N ^ q.toReal := by
    rw [hN, besovNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt
      (measurable_of_countable _).aestronglyMeasurable, lintegral_count, ← ENNReal.rpow_mul, one_div_mul_cancel hpos.ne', ENNReal.rpow_one]
    simp
  calc ∑' k, eLpNorm (χ.piece k g) p volume ^ (2 : ℝ)
      ≤ ∑' k, eLpNorm (χ.piece k g) p volume ^ q.toReal * N ^ (2 - q.toReal) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        calc _ = eLpNorm (χ.piece k g) p volume ^ (q.toReal + (2 - q.toReal)) := by ring_nf
          _ = _ := ENNReal.rpow_add_of_nonneg _ _ hpos.le (by linarith)
          _ ≤ _ := by
            gcongr
            exact ha k
    _ = N ^ q.toReal * N ^ (2 - q.toReal) := by rw [ENNReal.tsum_mul_right, hNq]
    _ = N ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hpos.le (by linarith)]
        congr 1; ring

/-- `B^0_{2,q}(V)` is contained in `L²(V)` for `q ≤ 2`. -/
theorem embedding_two {q : ℝ≥0∞} (hq : 1 ≤ q) (hq2 : q ≤ 2) (g : 𝓢(V, ℂ)) :
    eLpNorm g 2 volume ≤ 2 * χ.besovNorm 0 2 q g := by
  have h := (χ.eLpNorm_two_sq_le g).trans (mul_le_mul_right (χ.tsum_sq_le_besovNorm 2 hq hq2 g) _)
  rw [← ENNReal.rpow_le_rpow_iff (z := 2) two_pos]
  refine h.trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ two_pos.le]
  gcongr
  simp only [ENNReal.rpow_ofNat]
  norm_num

end DyadicCutoff

end PoissonBesovDichotomy
