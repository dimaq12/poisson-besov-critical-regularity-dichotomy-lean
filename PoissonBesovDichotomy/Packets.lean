import PoissonBesovDichotomy.Embedding

/-!
# Trains of wave packets

A wave packet is a Schwartz function whose Fourier transform is a modulated bump in a small ball
around a given frequency. We consider sums of `M` packets with frequencies in the annuli
`(3/4) 2^k ≤ ‖ξ‖ ≤ 2^k`, `1 ≤ k ≤ M`, and compute their Besov norms.
-/

noncomputable section

open MeasureTheory Real FourierTransform SchwartzMap ENNReal Set Filter
open scoped Topology RealInnerProductSpace ComplexConjugate ContDiff

namespace PoissonBesovDichotomy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable (V) in
/-- The bump function in the frequency space: one on the ball of radius `1/32`, zero outside the
ball of radius `1/16`. -/
def bump : ContDiffBump (0 : V) := ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩

/-- The Fourier transform of a wave packet with frequency `c` and position `z`. -/
def packetHatFun (c z ξ : V) : ℂ :=
  Complex.exp (((-(2 * π * ⟪ξ, z⟫) : ℝ) : ℂ) * Complex.I) * ((bump V (ξ - c) : ℝ) : ℂ)

omit [MeasurableSpace V] [BorelSpace V] in
theorem packetHatFun_contDiff (c z : V) : ContDiff ℝ ∞ (packetHatFun c z) := by
  unfold packetHatFun
  have h1 : ContDiff ℝ ∞ fun ξ : V => ((bump V (ξ - c) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((bump V).contDiff.comp (contDiff_id.sub contDiff_const))
  have h3 : ContDiff ℝ ∞ fun ξ : V => -(2 * π * ⟪ξ, z⟫) :=
    (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).neg
  have h2 : ContDiff ℝ ∞ fun ξ : V => ((-(2 * π * ⟪ξ, z⟫) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp h3
  exact (h2.mul contDiff_const).cexp.mul h1

omit [MeasurableSpace V] [BorelSpace V] in
theorem bump_eq_zero {ξ : V} (h : 1 / 16 ≤ ‖ξ‖) : bump V ξ = 0 :=
  (bump V).zero_of_le_dist (by simpa [bump] using h)

omit [MeasurableSpace V] [BorelSpace V] in
theorem packetHatFun_hasCompactSupport (c z : V) : HasCompactSupport (packetHatFun c z) :=
  HasCompactSupport.intro (isCompact_closedBall c (1 / 16)) fun ξ hξ => by
    rw [packetHatFun, bump_eq_zero, Complex.ofReal_zero, mul_zero]
    rw [← dist_eq_norm]
    exact (not_le.1 fun h => hξ (Metric.mem_closedBall.2 h)).le

/-- The Fourier transform of a wave packet, as a Schwartz function. -/
def packetHat (c z : V) : 𝓢(V, ℂ) :=
  (packetHatFun_hasCompactSupport c z).toSchwartzMap (packetHatFun_contDiff c z)

/-- The wave packet with frequency `c` and position `z`. -/
def packet (c z : V) : 𝓢(V, ℂ) := 𝓕⁻ (packetHat c z)

theorem fourier_packet (c z ξ : V) : 𝓕 (packet c z) ξ = packetHatFun c z ξ := by
  rw [packet, fourier_fourierInv_eq]; rfl

variable (V) in
/-- The common profile of all packets. -/
def profile : 𝓢(V, ℂ) := packet 0 0

theorem packet_apply (c z x : V) :
    packet c z x = Complex.exp (((2 * π * ⟪c, x - z⟫ : ℝ) : ℂ) * Complex.I) * profile V (x - z) := by
  rw [packet, SchwartzMap.fourierInv_coe, fourierInv_eq', profile, packet,
    SchwartzMap.fourierInv_coe, fourierInv_eq', ← integral_const_mul,
    ← integral_add_right_eq_self _ c]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  change _ • packetHatFun c z (ξ + c) = _ * (_ • packetHatFun 0 0 ξ)
  simp only [packetHatFun, add_sub_cancel_right, sub_zero, inner_zero_right, mul_zero, neg_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, smul_eq_mul, ← mul_assoc]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [inner_add_left, inner_sub_right]
  push_cast
  ring

theorem norm_packet (c z x : V) : ‖packet c z x‖ = ‖profile V (x - z)‖ := by
  rw [packet_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem eLpNorm_packet (c z : V) (p : ℝ≥0∞) :
    eLpNorm (packet c z) p volume = eLpNorm (profile V) p volume := by
  have h := eLpNorm_comp_measurePreserving (p := p) (profile V).continuous.aestronglyMeasurable
    (measurePreserving_sub_right (volume : Measure V) z)
  rw [← h]
  exact eLpNorm_congr_norm_ae (packet c z).continuous.aestronglyMeasurable
    ((profile V).continuous.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun x => norm_packet c z x)

/-- The frequency of the `k`-th packet. -/
def freq (e : V) (k : ℕ) : V := (7 / 8 * (2 : ℝ) ^ k) • e

omit [MeasurableSpace V] [BorelSpace V] in
theorem norm_mem_of_packetHatFun_ne {e : V} (he : ‖e‖ = 1) {k : ℕ} (hk : 1 ≤ k) {z ξ : V}
    (h : packetHatFun (freq e k) z ξ ≠ 0) : 3 / 4 * 2 ^ k ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 ^ k := by
  have h1 : ‖ξ - freq e k‖ < 1 / 16 := by
    by_contra h2
    exact h (by rw [packetHatFun, bump_eq_zero (not_lt.1 h2), Complex.ofReal_zero, mul_zero])
  have h2 : ‖freq e k‖ = 7 / 8 * 2 ^ k := by
    rw [freq, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
  have h3 : (2 : ℝ) ≤ 2 ^ k := by
    simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hk
  have h4 := abs_norm_sub_norm_le ξ (freq e k)
  rw [abs_le, h2] at h4
  constructor <;> linarith [h4.1, h4.2]

/-- The sum of the packets with frequencies `freq e k` and positions `z k`, `1 ≤ k ≤ M`. -/
def train (e : V) (z : ℕ → V) (M : ℕ) : 𝓢(V, ℂ) := ∑ k ∈ Finset.Icc 1 M, packet (freq e k) (z k)

theorem fourier_train (e : V) (z : ℕ → V) (M : ℕ) (ξ : V) :
    𝓕 (train e z M) ξ = ∑ k ∈ Finset.Icc 1 M, packetHatFun (freq e k) (z k) ξ := by
  have : 𝓕 (train e z M) = ∑ k ∈ Finset.Icc 1 M, 𝓕 (packet (freq e k) (z k)) :=
    map_sum (fourierCLM ℂ 𝓢(V, ℂ)) _ _
  rw [this, SchwartzMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ => fourier_packet _ _ _

theorem norm_le_of_fourier_train_ne {e : V} (he : ‖e‖ = 1) (z : ℕ → V) (M : ℕ) {ξ : V}
    (h : 𝓕 (train e z M) ξ ≠ 0) : ‖ξ‖ ≤ 2 ^ M := by
  rw [fourier_train] at h
  obtain ⟨k, hk, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_Icc] at hk
  exact (norm_mem_of_packetHatFun_ne he hk.1 h).2.trans (pow_le_pow_right₀ one_le_two hk.2)

/-- The Littlewood–Paley pieces of the train are its packets. -/
theorem piece_train (χ : DyadicCutoff V) {e : V} (he : ‖e‖ = 1) (z : ℕ → V) (M k : ℕ) :
    χ.piece k (train e z M) = if k ∈ Finset.Icc 1 M then packet (freq e k) (z k) else 0 := by
  apply (fourierCLE ℂ 𝓢(V, ℂ)).injective
  ext ξ
  have h1 : ∀ j ∈ Finset.Icc 1 M, (χ.phi k ξ : ℂ) * packetHatFun (freq e j) (z j) ξ
      = if j = k then packetHatFun (freq e j) (z j) ξ else 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    by_cases h : packetHatFun (freq e j) (z j) ξ = 0
    · simp [h]
    · obtain ⟨a, b⟩ := norm_mem_of_packetHatFun_ne he hj.1 h
      split_ifs with hjk
      · subst hjk
        rw [χ.phi_eq_one hj.1 a b, Complex.ofReal_one, one_mul]
      · rw [χ.phi_eq_zero hj.1 hjk a b, Complex.ofReal_zero, zero_mul]
  rw [fourierCLE_apply, fourierCLE_apply, χ.fourier_piece, fourier_train, Finset.mul_sum,
    Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  split_ifs with h
  · exact (fourier_packet _ _ _).symm
  · have : 𝓕 (0 : 𝓢(V, ℂ)) = 0 := map_zero (fourierCLM ℂ 𝓢(V, ℂ))
    rw [this]; rfl

/-- The norm of the train in `B^0_{p,q}` is exactly `M^(1/q)` times the norm of the profile. -/
theorem besovNorm_train (χ : DyadicCutoff V) {e : V} (he : ‖e‖ = 1) (z : ℕ → V) {M : ℕ}
    (hM : 1 ≤ M) (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : q ≠ 0) :
    χ.besovNorm 0 p q (train e z M)
      = eLpNorm (profile V) p volume * (M : ℝ≥0∞) ^ (1 / q.toReal) := by
  have h : (fun k : ℕ => ENNReal.ofReal (2 ^ ((k : ℝ) * 0)) *
      eLpNorm (χ.piece k (train e z M)) p volume)
      = (↑(Finset.Icc 1 M) : Set ℕ).indicator fun _ => eLpNorm (profile V) p volume := by
    ext k
    rw [piece_train χ he]
    by_cases hk : k ∈ Finset.Icc 1 M
    · rw [if_pos hk, Set.indicator_of_mem (Finset.mem_coe.2 hk), eLpNorm_packet]
      simp
    · rw [if_neg hk, Set.indicator_of_notMem (fun h => hk (Finset.mem_coe.1 h))]
      simp
  rw [DyadicCutoff.besovNorm, h, eLpNorm_indicator_const' (Finset.measurableSet _).nullMeasurableSet
    _ hq, Measure.count_apply_finset, Nat.card_Icc, eNorm_eq_self, Nat.add_sub_cancel]
  rw [Measure.count_apply_finset, Nat.card_Icc]
  simpa using by omega

variable (V) in
/-- The energy of the profile. -/
def energy : ℝ := ∫ ξ : V, bump V ξ ^ 2

theorem energy_pos : 0 < energy V := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (0 : V)) ?_ ?_ ?_ ?_
  · exact (bump V).continuous.pow 2
  · exact (bump V).hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  · exact fun x => sq_nonneg _
  · have : bump V 0 = 1 := (bump V).one_of_mem_closedBall (by simp [bump])
    simp [this]

omit [MeasurableSpace V] [BorelSpace V] in
theorem norm_packetHatFun (c z ξ : V) : ‖packetHatFun c z ξ‖ = bump V (ξ - c) := by
  rw [packetHatFun, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (bump V).nonneg]

theorem norm_sq_fourier_train {e : V} (he : ‖e‖ = 1) (z : ℕ → V) (M : ℕ) (ξ : V) :
    ‖𝓕 (train e z M) ξ‖ ^ 2 = ∑ k ∈ Finset.Icc 1 M, bump V (ξ - freq e k) ^ 2 := by
  rw [fourier_train]
  by_cases h : ∃ k ∈ Finset.Icc 1 M, packetHatFun (freq e k) (z k) ξ ≠ 0
  · obtain ⟨k, hk, hne⟩ := h
    have hk1 := (Finset.mem_Icc.1 hk).1
    obtain ⟨a, b⟩ := norm_mem_of_packetHatFun_ne he hk1 hne
    have h0 : ∀ j ∈ Finset.Icc 1 M, j ≠ k → packetHatFun (freq e j) (z j) ξ = 0 := by
      intro j hj hjk
      by_contra hj'
      have hj1 := (Finset.mem_Icc.1 hj).1
      obtain ⟨a', b'⟩ := norm_mem_of_packetHatFun_ne he hj1 hj'
      rcases lt_or_gt_of_ne hjk with hlt | hlt
      · have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hlt
        rw [pow_succ] at this
        have : (0 : ℝ) < 2 ^ j := by positivity
        linarith
      · have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ j := pow_le_pow_right₀ one_le_two hlt
        rw [pow_succ] at this
        have : (0 : ℝ) < 2 ^ k := by positivity
        linarith
    rw [Finset.sum_eq_single_of_mem k hk h0, Finset.sum_eq_single_of_mem k hk fun j hj hjk => by
      rw [← norm_packetHatFun _ (z j), h0 j hj hjk]; simp, norm_packetHatFun]
  · push Not at h
    rw [Finset.sum_eq_zero h, Finset.sum_eq_zero fun j hj => by
      rw [← norm_packetHatFun _ (z j), h j hj]; simp]
    simp

theorem integrable_bump_sq (c : V) : Integrable fun ξ : V => bump V (ξ - c) ^ 2 := by
  have h1 : HasCompactSupport fun ξ : V => bump V ξ ^ 2 :=
    (bump V).hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have h2 : Continuous fun ξ : V => bump V ξ ^ 2 := (bump V).continuous.pow 2
  have h : Integrable fun ξ : V => bump V ξ ^ 2 := h2.integrable_of_hasCompactSupport h1
  exact h.comp_sub_right c

theorem integral_norm_sq_fourier_train {e : V} (he : ‖e‖ = 1) (z : ℕ → V) (M : ℕ) :
    ∫ ξ, ‖𝓕 (train e z M) ξ‖ ^ 2 = M * energy V := by
  simp_rw [norm_sq_fourier_train he]
  rw [integral_finsetSum _ fun k _ => integrable_bump_sq _]
  simp_rw [integral_sub_right_eq_self (fun ξ : V => bump V ξ ^ 2)]
  simp [energy]

theorem eLpNorm_two_train {e : V} (he : ‖e‖ = 1) (z : ℕ → V) (M : ℕ) :
    eLpNorm (train e z M) 2 volume = ENNReal.ofReal (√(M * energy V)) := by
  rw [← eLpNorm_fourier_two, MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ofNat_ne_top
    ((𝓕 (train e z M) : 𝓢(V, ℂ)).memLp 2 volume)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [integral_norm_sq_fourier_train he, Real.sqrt_eq_rpow, one_div]

end PoissonBesovDichotomy
