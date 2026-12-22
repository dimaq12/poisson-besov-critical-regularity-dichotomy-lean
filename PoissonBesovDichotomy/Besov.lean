import PoissonBesovDichotomy.Poisson

/-!
# Littlewood–Paley pieces and Besov norms of Schwartz functions

Mathlib has no Besov spaces. We define the usual norm of `B^s_{p,q}(V)` on Schwartz functions by a
smooth dyadic resolution of the frequency space. All statements hold for every resolution.
-/

noncomputable section

open MeasureTheory Real FourierTransform SchwartzMap ENNReal Set Filter
open scoped Topology RealInnerProductSpace ComplexConjugate ContDiff

namespace PoissonBesovDichotomy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A smooth cutoff, equal to one on the unit ball and vanishing for `‖ξ‖ ≥ 3/2`. -/
structure DyadicCutoff (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- the cutoff function -/
  toFun : V → ℝ
  smooth : ContDiff ℝ ∞ toFun
  eq_one : ∀ ξ, ‖ξ‖ ≤ 1 → toFun ξ = 1
  eq_zero : ∀ ξ, 3 / 2 ≤ ‖ξ‖ → toFun ξ = 0

omit [MeasurableSpace V] [BorelSpace V] in
theorem nonempty_dyadicCutoff : Nonempty (DyadicCutoff V) := by
  let b : ContDiffBump (0 : V) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  refine ⟨⟨b, b.contDiff, fun ξ h => b.one_of_mem_closedBall (by simpa using h), fun ξ h =>
    b.zero_of_le_dist (by simpa using h)⟩⟩

namespace DyadicCutoff

variable (χ : DyadicCutoff V)

/-- The dilated cutoff `ξ ↦ χ (2^(-k) ξ)`. -/
def dil (k : ℕ) (ξ : V) : ℝ := χ.toFun (((2 : ℝ) ^ k)⁻¹ • ξ)

/-- The dyadic resolution: `φ₀ = χ` and `φ_k = χ (2^(-k) ·) - χ (2^(-k+1) ·)`. -/
def phi : ℕ → V → ℝ
  | 0 => χ.dil 0
  | k + 1 => fun ξ => χ.dil (k + 1) ξ - χ.dil k ξ

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem dil_eq_one {k : ℕ} {ξ : V} (h : ‖ξ‖ ≤ 2 ^ k) : χ.dil k ξ = 1 := by
  refine χ.eq_one _ ?_
  rw [norm_smul, norm_inv, norm_pow, Real.norm_ofNat, inv_mul_le_iff₀ (by positivity)]
  simpa using h

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem dil_eq_zero {k : ℕ} {ξ : V} (h : 3 / 2 * 2 ^ k ≤ ‖ξ‖) : χ.dil k ξ = 0 := by
  refine χ.eq_zero _ ?_
  rw [norm_smul, norm_inv, norm_pow, Real.norm_ofNat, le_inv_mul_iff₀ (by positivity)]
  linarith

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem dil_smooth (k : ℕ) : ContDiff ℝ ∞ (χ.dil k) :=
  χ.smooth.comp (contDiff_const_smul _)

omit [MeasurableSpace V] [BorelSpace V] in
theorem dil_hasCompactSupport (k : ℕ) : HasCompactSupport (χ.dil k) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : V) (3 / 2 * 2 ^ k)) fun ξ hξ =>
    χ.dil_eq_zero (by simpa using (not_le.1 (by simpa using hξ)).le)

omit [MeasurableSpace V] [BorelSpace V] in
theorem dil_temperate (k : ℕ) : (χ.dil k).HasTemperateGrowth :=
  (χ.dil_hasCompactSupport k).hasTemperateGrowth (χ.dil_smooth k)

omit [MeasurableSpace V] [BorelSpace V] in
theorem phi_temperate (k : ℕ) : (χ.phi k).HasTemperateGrowth := by
  cases k with
  | zero => exact χ.dil_temperate 0
  | succ k => exact (χ.dil_temperate (k + 1)).sub (χ.dil_temperate k)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem sum_phi (n : ℕ) (ξ : V) : ∑ k ∈ Finset.range (n + 1), χ.phi k ξ = χ.dil n ξ := by
  induction n with
  | zero => simp [phi]
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp [phi]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- The function `φ_k` is one on the annulus `(3/4) 2^k ≤ ‖ξ‖ ≤ 2^k`, `k ≥ 1`. -/
theorem phi_eq_one {k : ℕ} (hk : 1 ≤ k) {ξ : V} (h1 : 3 / 4 * 2 ^ k ≤ ‖ξ‖) (h2 : ‖ξ‖ ≤ 2 ^ k) :
    χ.phi k ξ = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
  simp only [phi]
  rw [χ.dil_eq_one h2, χ.dil_eq_zero (by linarith), sub_zero]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- The function `φ_k` vanishes on the annuli of the other indices. -/
theorem phi_eq_zero {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≠ k) {ξ : V} (h1 : 3 / 4 * 2 ^ j ≤ ‖ξ‖)
    (h2 : ‖ξ‖ ≤ 2 ^ j) : χ.phi k ξ = 0 := by
  have hbig : ∀ i, i < j → χ.dil i ξ = 0 := fun i hi => χ.dil_eq_zero (by
    have : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hi
    rw [pow_succ] at this; linarith)
  have hsmall : ∀ i, j ≤ i → χ.dil i ξ = 1 := fun i hi => χ.dil_eq_one
    (h2.trans (pow_le_pow_right₀ (by norm_num) hi))
  cases k with
  | zero => exact hbig 0 hj
  | succ k =>
    simp only [phi]
    rcases lt_or_gt_of_ne hjk with h | h
    · rw [hsmall _ h.le, hsmall _ (Nat.lt_succ_iff.1 h), sub_self]
    · rw [hbig _ h, hbig _ (by omega), sub_self]

/-- The Littlewood–Paley piece `φ_k(D) g`. -/
def piece (k : ℕ) (g : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := fourierMultiplierCLM ℂ (χ.phi k) g

theorem fourier_piece (k : ℕ) (g : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (χ.piece k g) ξ = (χ.phi k ξ : ℂ) * 𝓕 g ξ := by
  rw [piece, fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    smulLeftCLM_apply_apply (χ.phi_temperate k), Complex.real_smul]

/-- The norm of the Besov space `B^s_{p,q}(V)`, for Schwartz functions. -/
def besovNorm (s : ℝ) (p q : ℝ≥0∞) (g : 𝓢(V, ℂ)) : ℝ≥0∞ :=
  eLpNorm (fun k : ℕ => ENNReal.ofReal (2 ^ ((k : ℝ) * s)) * eLpNorm (χ.piece k g) p volume) q
    Measure.count

theorem piece_smul (k : ℕ) (c : ℂ) (g : 𝓢(V, ℂ)) : χ.piece k (c • g) = c • χ.piece k g := by
  apply (fourierCLE ℂ 𝓢(V, ℂ)).injective
  ext ξ
  simp only [fourierCLE_apply, FourierTransform.fourier_smul, SchwartzMap.smul_apply, fourier_piece,
    smul_eq_mul]
  ring

theorem besovNorm_smul_le (s : ℝ) (p q : ℝ≥0∞) (c : ℂ) (g : 𝓢(V, ℂ)) :
    χ.besovNorm s p q (c • g) ≤ ‖c‖ₑ * χ.besovNorm s p q g := by
  have h : (fun k : ℕ => ENNReal.ofReal (2 ^ ((k : ℝ) * s)) * eLpNorm (χ.piece k (c • g)) p volume)
      = fun k : ℕ => ‖c‖ₑ * (ENNReal.ofReal (2 ^ ((k : ℝ) * s)) *
        eLpNorm (χ.piece k g) p volume) := by
    ext k
    have h2 : eLpNorm (χ.piece k (c • g)) p volume = ‖c‖ₑ * eLpNorm (χ.piece k g) p volume := by
      rw [piece_smul]
      exact eLpNorm_const_smul c (χ.piece k g) p volume
    rw [h2]
    exact mul_left_comm _ _ _
  rw [besovNorm, h, eLpNorm_const_mul_ennreal (measurable_of_countable _).aestronglyMeasurable]
  exact le_rfl

end DyadicCutoff

end PoissonBesovDichotomy
