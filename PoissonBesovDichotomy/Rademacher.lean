import PoissonBesovDichotomy.LowerBound

/-!
# Failure of `R`-boundedness for `p < 2`

For `1 ≤ p < 2` the set `{⟨μ⟩^(1/p) K_μ : μ ≥ 0}` is not `R`-bounded into `L^p` of the half-space,
whatever homogeneous norm is used for the boundary data. A single function on the boundary
suffices.
-/

noncomputable section

open MeasureTheory Real FourierTransform SchwartzMap ENNReal Set Filter
open scoped Topology RealInnerProductSpace ComplexConjugate

namespace PoissonBesovDichotomy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The sign attached to a Boolean value. -/
def sgn (b : Bool) : ℂ := if b then 1 else -1

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

theorem norm_sgn (b : Bool) : ‖sgn b‖ = 1 := by cases b <;> simp [sgn]

/-- The mean value over all choices of `J` signs. -/
def signAvg {J : ℕ} (f : (Fin J → Bool) → ℝ≥0∞) : ℝ≥0∞ := ∑ ε, (2 ^ J : ℝ≥0∞)⁻¹ * f ε

theorem sum_weights (J : ℕ) : ∑ _ε : Fin J → Bool, (2 ^ J : ℝ≥0∞)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

theorem signAvg_mono {J : ℕ} {f g : (Fin J → Bool) → ℝ≥0∞} (h : ∀ ε, f ε ≤ g ε) :
    signAvg f ≤ signAvg g :=
  Finset.sum_le_sum fun ε _ => mul_le_mul_right (h ε) _

/-- The change of all signs except the `k`-th one. -/
def flipOthers {J : ℕ} (k : Fin J) (ε : Fin J → Bool) : Fin J → Bool :=
  fun j => if j = k then ε j else !(ε j)

theorem flipOthers_involutive {J : ℕ} (k : Fin J) : Function.Involutive (flipOthers k) := by
  intro ε; ext j; by_cases h : j = k <;> simp [flipOthers, h]

/-- The contraction principle for a single coefficient. -/
theorem coeff_le_signAvg {J : ℕ} (a : Fin J → ℂ) (k : Fin J) {r : ℝ} (hr : 1 ≤ r) :
    ‖a k‖ₑ ^ r ≤ signAvg fun ε => ‖∑ j, sgn (ε j) * a j‖ₑ ^ r := by
  set S : (Fin J → Bool) → ℂ := fun ε => ∑ j, sgn (ε j) * a j with hS
  have h1 : ∀ ε, S ε + S (flipOthers k ε) = 2 * (sgn (ε k) * a k) := by
    intro ε
    rw [hS, ← Finset.sum_add_distrib, Finset.sum_eq_single k]
    · simp [flipOthers]; ring
    · intro j _ hj
      simp [flipOthers, hj, sgn_not]
    · simp
  have h2 : ∀ ε, ‖a k‖ₑ ^ r ≤ 2⁻¹ * ‖S ε‖ₑ ^ r + 2⁻¹ * ‖S (flipOthers k ε)‖ₑ ^ r := by
    intro ε
    have h3 : ‖a k‖ₑ ≤ 2⁻¹ * ‖S ε‖ₑ + 2⁻¹ * ‖S (flipOthers k ε)‖ₑ := by
      have h4 : ‖a k‖ ≤ 1 / 2 * ‖S ε‖ + 1 / 2 * ‖S (flipOthers k ε)‖ := by
        have h5 := norm_add_le (S ε) (S (flipOthers k ε))
        rw [h1, norm_mul, norm_mul, norm_sgn, one_mul, Complex.norm_ofNat] at h5
        linarith
      have h6 := ENNReal.ofReal_le_ofReal h4
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by norm_num), ofReal_norm, ofReal_norm, ofReal_norm] at h6
      simpa using h6
    refine (ENNReal.rpow_le_rpow h3 (by linarith)).trans ?_
    exact ENNReal.rpow_arith_mean_le_arith_mean2_rpow _ _ _ _ ENNReal.inv_two_add_inv_two hr
  have h7 : ∑ ε, (2 ^ J : ℝ≥0∞)⁻¹ * ‖S (flipOthers k ε)‖ₑ ^ r
      = ∑ ε, (2 ^ J : ℝ≥0∞)⁻¹ * ‖S ε‖ₑ ^ r :=
    Equiv.sum_comp (flipOthers_involutive k).toPerm fun ε => (2 ^ J : ℝ≥0∞)⁻¹ * ‖S ε‖ₑ ^ r
  calc ‖a k‖ₑ ^ r = ∑ _ε : Fin J → Bool, (2 ^ J : ℝ≥0∞)⁻¹ * ‖a k‖ₑ ^ r := by
        rw [← Finset.sum_mul, sum_weights, one_mul]
    _ ≤ ∑ ε, (2 ^ J : ℝ≥0∞)⁻¹ * (2⁻¹ * ‖S ε‖ₑ ^ r + 2⁻¹ * ‖S (flipOthers k ε)‖ₑ ^ r) :=
        Finset.sum_le_sum fun ε _ => mul_le_mul_right (h2 ε) _
    _ = 2⁻¹ * ∑ ε, (2 ^ J : ℝ≥0∞)⁻¹ * ‖S ε‖ₑ ^ r
        + 2⁻¹ * ∑ ε, (2 ^ J : ℝ≥0∞)⁻¹ * ‖S (flipOthers k ε)‖ₑ ^ r := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ε _ => by ring
    _ = signAvg fun ε => ‖S ε‖ₑ ^ r := by
        rw [h7, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul, signAvg]

/-- The change of the `i`-th sign. -/
def flipOne {J : ℕ} (i : Fin J) (ε : Fin J → Bool) : Fin J → Bool :=
  fun j => if j = i then !(ε j) else ε j

theorem flipOne_involutive {J : ℕ} (i : Fin J) : Function.Involutive (flipOne i) := by
  intro ε; ext j; by_cases h : j = i <;> simp [flipOne, h]

/-- The orthogonality of the signs. -/
theorem sum_norm_sq_signs (J : ℕ) :
    ∑ ε : Fin J → Bool, ‖∑ j, sgn (ε j)‖ ^ 2 = 2 ^ J * J := by
  let σ : Bool → ℝ := fun b => if b then 1 else -1
  have h1 : ∀ ε : Fin J → Bool, ‖∑ j, sgn (ε j)‖ ^ 2 = ∑ i, ∑ j, σ (ε i) * σ (ε j) := by
    intro ε
    have : ∑ j, sgn (ε j) = ((∑ j, σ (ε j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases h : ε j <;> simp [sgn, σ]
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, Finset.sum_mul_sum]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ i : Fin J, ∑ ε : Fin J → Bool, ∑ j, σ (ε i) * σ (ε j) = 2 ^ J := by
    intro i
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · have : ∀ ε : Fin J → Bool, σ (ε i) * σ (ε i) = 1 := fun ε => by
        cases h : ε i <;> simp [σ]
      simp [this]
    · intro j _ hj
      have h3 : ∑ ε : Fin J → Bool, σ (flipOne i ε i) * σ (flipOne i ε j)
          = ∑ ε : Fin J → Bool, σ (ε i) * σ (ε j) :=
        Equiv.sum_comp (flipOne_involutive i).toPerm fun ε : Fin J → Bool => σ (ε i) * σ (ε j)
      have h4 : ∀ ε : Fin J → Bool, σ (flipOne i ε i) * σ (flipOne i ε j)
          = -(σ (ε i) * σ (ε j)) := by
        intro ε
        simp only [flipOne, if_true, if_neg hj]
        cases ε i <;> cases ε j <;> simp [σ]
      simp_rw [h4, Finset.sum_neg_distrib] at h3
      linarith
    · simp
  simp [h2, mul_comm]

/-- The moments of a sum of signs of order at most two. -/
theorem signAvg_sum_signs_le (J : ℕ) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    (signAvg fun ε : Fin J → Bool => ‖∑ j, sgn (ε j)‖ₑ ^ r) ≤ (J : ℝ≥0∞) ^ (r / 2) := by
  have h1 := ENNReal.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin J → Bool => (2 ^ J : ℝ≥0∞)⁻¹) (fun ε => ‖∑ j, sgn (ε j)‖ₑ ^ r) (sum_weights J)
    (p := 2 / r) ((one_le_div hr).2 hr2)
  have h2 : ∑ ε : Fin J → Bool, (2 ^ J : ℝ≥0∞)⁻¹ * (‖∑ j, sgn (ε j)‖ₑ ^ r) ^ (2 / r) = J := by
    have h3 : ∀ ε : Fin J → Bool, (‖∑ j, sgn (ε j)‖ₑ ^ r) ^ (2 / r)
        = ENNReal.ofReal (‖∑ j, sgn (ε j)‖ ^ 2) := by
      intro ε
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr.ne', ENNReal.rpow_ofNat, ← ofReal_norm,
        ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [h3]
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
      sum_norm_sq_signs, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow two_pos.le,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  rw [h2] at h1
  have h4 := ENNReal.rpow_le_rpow h1 (z := r / 2) (by positivity)
  rwa [← ENNReal.rpow_mul, div_mul_div_cancel₀ hr.ne', div_self two_ne_zero, ENNReal.rpow_one] at h4

/-- For every `g ≠ 0` the extension `K_μ g` has `L^p` norm bounded below at the heights
`y ≤ 1/μ`, uniformly in `μ ≥ 1`. -/
theorem exists_lower_single {g : 𝓢(V, ℂ)} (hg : g ≠ 0) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : ℝ, 1 ≤ μ → ∀ y ∈ Ioc 0 μ⁻¹,
      ENNReal.ofReal c ≤ eLpNorm (poisson μ g y) p volume := by
  set p' : ℝ≥0∞ := (1 - p⁻¹)⁻¹ with hp'def
  haveI : ENNReal.HolderConjugate p p' := ⟨by
    rw [hp'def, inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_one.2 hp), inv_one]⟩
  set Φ : V → ℝ := fun ξ => Real.exp (-(2 + 2 * π * ‖ξ‖)) * ‖𝓕 g ξ‖ ^ 2 with hΦdef
  have hΦc : Continuous Φ := by
    have := (𝓕 g).continuous
    simp only [hΦdef]; fun_prop
  have hsq : Integrable fun ξ => ‖𝓕 g ξ‖ ^ 2 := ((𝓕 g).memLp 2).integrable_norm_pow two_ne_zero
  have hΦ : Integrable Φ := by
    refine hsq.mono' hΦc.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 ?_)
    have := Real.pi_pos
    have : 0 ≤ 2 * π * ‖ξ‖ := by positivity
    linarith
  have hpos : 0 < ∫ ξ, Φ ξ := by
    have hne : 𝓕 g ≠ 0 := fun h => hg (by
      have : g = 𝓕⁻ (𝓕 g) := by simp
      rw [this, h]; exact map_zero (fourierInvCLM ℂ 𝓢(V, ℂ)))
    obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ, 𝓕 g ξ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (by ext ξ; exact hcon ξ)
    refine (integral_pos_iff_support_of_nonneg (fun ξ => by positivity) hΦ).2 ?_
    refine (hΦc.isOpen_support).measure_pos _ ⟨ξ₀, ?_⟩
    have : 0 < ‖𝓕 g ξ₀‖ := norm_pos_iff.2 hξ₀
    simp only [Function.mem_support, hΦdef]
    positivity
  set I : ℝ := (eLpNorm g p' volume).toReal with hI
  have hIf : eLpNorm g p' volume = ENNReal.ofReal I :=
    (ENNReal.ofReal_toReal (g.memLp p').eLpNorm_ne_top).symm
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  refine ⟨(∫ ξ, Φ ξ) / (I + 1), by positivity, fun μ hμ y hy => ?_⟩
  have hy1 : y ≤ 1 := hy.2.trans (inv_le_one_of_one_le₀ hμ)
  have hyμ : y * μ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hy.2 (by linarith : 0 ≤ μ)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  have h := pairing_lower (p := p) (p' := p') μ g g hy.1.le hΦ fun ξ => ?_
  · rw [ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.div_le_of_le_mul (h.trans (mul_le_mul_right ?_ _))
    rw [hIf]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [mul_assoc, Complex.mul_conj, Complex.re_ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    have hπ := Real.pi_pos
    have h1 : tau μ ξ ≤ 2 * μ + 2 * π * ‖ξ‖ := by
      rw [tau, Real.sqrt_le_left (by positivity)]
      have : 0 ≤ 2 * π * ‖ξ‖ := by positivity
      nlinarith
    calc tau μ ξ * y ≤ (2 * μ + 2 * π * ‖ξ‖) * y := mul_le_mul_of_nonneg_right h1 hy.1.le
      _ = 2 * (y * μ) + 2 * π * ‖ξ‖ * y := by ring
      _ ≤ 2 * 1 + 2 * π * ‖ξ‖ * 1 := by gcongr
      _ = 2 + 2 * π * ‖ξ‖ := by ring

/-- `R`-boundedness, with constant `C`, of the set `{⟨μ⟩^(1/p) K_μ : μ ≥ 0}` from the Schwartz
functions with a norm `N` to `L^p` of the half-space. Independent random signs are used and the
moments are of order `p`; other moments and complex Rademacher variables give equivalent
constants. -/
def RBoundedWith (N : 𝓢(V, ℂ) → ℝ≥0∞) (p : ℝ≥0∞) (C : ℝ≥0∞) : Prop :=
  ∀ (J : ℕ) (μ : Fin J → ℝ), (∀ j, 0 ≤ μ j) → ∀ g : Fin J → 𝓢(V, ℂ),
    (signAvg fun ε => halfSpaceNorm p (fun y x => ∑ j, sgn (ε j) *
        (((bracket (μ j) ^ (1 / p.toReal) : ℝ) : ℂ) * poisson (μ j) (g j) y x)) ^ p.toReal)
      ≤ C ^ p.toReal * signAvg fun ε => N (∑ j, sgn (ε j) • g j) ^ p.toReal

/-- **Growth of the Rademacher averages.** For one function `g ≠ 0` and `μ_j = 2^(j+1)`, `j < J`, the
`p`-th moment is at least `c J`. -/
theorem rademacher_lower {g : 𝓢(V, ℂ)} (hg : g ≠ 0) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ c : ℝ, 0 < c ∧ ∀ J : ℕ, ENNReal.ofReal (c * J) ≤
      signAvg fun ε : Fin J → Bool => halfSpaceNorm p (fun y x => ∑ j : Fin J, sgn (ε j) *
        (((bracket (2 ^ ((j : ℕ) + 1)) ^ (1 / p.toReal) : ℝ) : ℂ) *
          poisson (2 ^ ((j : ℕ) + 1)) g y x)) ^ p.toReal := by
  obtain ⟨c, hc, hlow⟩ := exists_lower_single hg hp
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hp1 : 1 ≤ p.toReal := by simpa using (ENNReal.toReal_le_toReal one_ne_top hp').2 hp
  refine ⟨c ^ p.toReal / 2, by positivity, fun J => ?_⟩
  set ν : ℕ → ℝ := fun j => 2 ^ (j + 1) with hν
  have hν1 : ∀ j, 1 ≤ ν j := fun j => one_le_pow₀ one_le_two
  have hν0 : ∀ j, 0 < ν j := fun j => by positivity
  let a : Fin J → V × ℝ → ℂ := fun j z =>
    ((bracket (ν j) ^ (1 / p.toReal) : ℝ) : ℂ) * poisson (ν j) g z.2 z.1
  have ha : ∀ j, Measurable (a j) := fun j =>
    (stronglyMeasurable_poisson (ν j) g).measurable.const_mul _
  let m : Measure (V × ℝ) := volume.prod (volume.restrict (Ioi 0))
  let I : ℕ → Set ℝ := fun j => Ioc (ν (j + 1))⁻¹ (ν j)⁻¹
  have hIm : ∀ j, MeasurableSet (I j) := fun j => measurableSet_Ioc
  have hdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j) := by
    have hanti : Antitone fun j => (ν j)⁻¹ := fun i j hij => by
      simp only [hν]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    intro i j hij
    exact hanti.pairwise_disjoint_on_Ioc_succ hij
  -- the average of the norms as an integral
  have h1 : (signAvg fun ε : Fin J → Bool => halfSpaceNorm p (fun y x => ∑ j : Fin J, sgn (ε j) *
        (((bracket (2 ^ ((j : ℕ) + 1)) ^ (1 / p.toReal) : ℝ) : ℂ) *
          poisson (2 ^ ((j : ℕ) + 1)) g y x)) ^ p.toReal)
      = ∫⁻ z, signAvg (fun ε : Fin J → Bool => ‖∑ j, sgn (ε j) * a j z‖ₑ ^ p.toReal) ∂m := by
    have hS : ∀ ε : Fin J → Bool, Measurable fun z => ∑ j, sgn (ε j) * a j z := fun ε =>
      Finset.measurable_sum _ fun j _ => (ha j).const_mul _
    simp only [signAvg]
    rw [lintegral_finsetSum _ fun ε _ => ((hS ε).eNorm.pow_const _).const_mul _]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [lintegral_const_mul _ ((hS ε).eNorm.pow_const _)]
    congr 1
    rw [halfSpaceNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'
      (hS ε).aestronglyMeasurable, ← ENNReal.rpow_mul, one_div_mul_cancel hpos.ne', ENNReal.rpow_one]
  rw [h1]
  -- the contribution of a single layer
  have h2 : ∀ k : Fin J, ENNReal.ofReal (c ^ p.toReal / 2)
      ≤ ∫⁻ z, (I k).indicator (fun _ => (1 : ℝ≥0∞)) z.2 * ‖a k z‖ₑ ^ p.toReal ∂m := by
    intro k
    have hmeas : Measurable fun z : V × ℝ =>
        (I k).indicator (fun _ => (1 : ℝ≥0∞)) z.2 * ‖a k z‖ₑ ^ p.toReal :=
      ((measurable_const.indicator (hIm k)).comp measurable_snd).mul ((ha k).eNorm.pow_const _)
    have hsub : I k ⊆ Ioi (0 : ℝ) := fun y hy => (inv_pos.2 (hν0 _)).trans hy.1
    have h3 : ∀ y ∈ I k, ENNReal.ofReal (ν k * c ^ p.toReal) ≤ ∫⁻ x, ‖a k (x, y)‖ₑ ^ p.toReal := by
      intro y hy
      have hy' : y ∈ Ioc 0 (ν k)⁻¹ := ⟨hsub hy, hy.2⟩
      have h4 := ENNReal.rpow_le_rpow (hlow (ν k) (hν1 k) y hy') hpos.le
      have hcont := continuous_poisson (ν k) g hy'.1.le
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hcont.aestronglyMeasurable,
        ← ENNReal.rpow_mul, one_div_mul_cancel hpos.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_pos hc] at h4
      have hB := bracket_pos (ν k)
      have hνB : ν k ≤ bracket (ν k) := Real.le_sqrt_of_sq_le (by linarith)
      have h5 : ∀ x : V, ‖a k (x, y)‖ₑ ^ p.toReal
          = ENNReal.ofReal (bracket (ν k)) * ‖poisson (ν k) g y x‖ₑ ^ p.toReal := by
        intro x
        simp only [a]
        rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hpos.le]
        congr 1
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hpos.le, ← Real.rpow_mul hB.le,
          one_div_mul_cancel hpos.ne', Real.rpow_one]
      simp_rw [h5]
      rw [lintegral_const_mul' _ _ ofReal_ne_top, ENNReal.ofReal_mul (hν0 k).le]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hνB) h4
    rw [lintegral_prod_symm _ hmeas.aemeasurable]
    calc ENNReal.ofReal (c ^ p.toReal / 2)
        = ENNReal.ofReal (ν k * c ^ p.toReal) * volume (I k) := by
          rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [hν]
          rw [pow_succ _ ((k : ℕ) + 1)]
          field_simp
          norm_num
      _ = ∫⁻ y in I k, ENNReal.ofReal (ν k * c ^ p.toReal) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in I k, ∫⁻ x, (I k).indicator (fun _ => (1 : ℝ≥0∞)) y * ‖a k (x, y)‖ₑ ^ p.toReal := by
          refine setLIntegral_mono' (hIm k) fun y hy => ?_
          simp only [Set.indicator_of_mem hy, one_mul]
          exact h3 y hy
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
  calc ENNReal.ofReal (c ^ p.toReal / 2 * J)
      = ∑ _k : Fin J, ENNReal.ofReal (c ^ p.toReal / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ∑ k : Fin J, ∫⁻ z, (I k).indicator (fun _ => (1 : ℝ≥0∞)) z.2 * ‖a k z‖ₑ ^ p.toReal ∂m :=
        Finset.sum_le_sum fun k _ => h2 k
    _ = ∫⁻ z, ∑ k : Fin J, (I k).indicator (fun _ => (1 : ℝ≥0∞)) z.2 * ‖a k z‖ₑ ^ p.toReal ∂m :=
        (lintegral_finsetSum Finset.univ
          (f := fun (k : Fin J) z => (I k).indicator (fun _ => (1 : ℝ≥0∞)) z.2 * ‖a k z‖ₑ ^ p.toReal)
          fun k _ => ((measurable_const.indicator (hIm k)).comp measurable_snd).mul
            ((ha k).eNorm.pow_const _)).symm
    _ ≤ _ := by
        refine lintegral_mono fun z => ?_
        by_cases hz : ∃ k : Fin J, z.2 ∈ I k
        · obtain ⟨k, hk⟩ := hz
          rw [Finset.sum_eq_single k]
          · rw [Set.indicator_of_mem hk, one_mul]
            exact coeff_le_signAvg (fun j => a j z) k hp1
          · intro j _ hj
            have : z.2 ∉ I j := fun hj' =>
              Set.disjoint_left.1 (hdisj j k fun h => hj (Fin.ext h)) hj' hk
            rw [Set.indicator_of_notMem this, zero_mul]
          · simp
        · push Not at hz
          rw [Finset.sum_eq_zero fun k _ => by rw [Set.indicator_of_notMem (hz k), zero_mul]]
          exact zero_le

/-- **Failure of `R`-boundedness for `p < 2`.** Let `N` be any functional on the Schwartz functions
with `N (c g) ≤ |c| N g` which is finite at some `g ≠ 0`. Then `{⟨μ⟩^(1/p) K_μ : μ ≥ 0}` is not
`R`-bounded from the Schwartz functions with the norm `N` to `L^p` of the half-space. -/
theorem not_rBounded {N : 𝓢(V, ℂ) → ℝ≥0∞} (hN : ∀ (c : ℂ) (g : 𝓢(V, ℂ)), N (c • g) ≤ ‖c‖ₑ * N g)
    {g : 𝓢(V, ℂ)} (hg : g ≠ 0) (hNg : N g ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp2 : p < 2)
    {C : ℝ≥0∞} (hC : C ≠ ∞) : ¬ RBoundedWith N p C := by
  intro H
  have hp' : p ≠ ∞ := (hp2.trans ofNat_lt_top).ne
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hr2 : p.toReal < 2 := by simpa using (ENNReal.toReal_lt_toReal hp' ofNat_ne_top).2 hp2
  obtain ⟨c, hc, hlow⟩ := rademacher_lower hg hp hp'
  set K : ℝ≥0∞ := (C * N g) ^ p.toReal with hK
  have hKt : K ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hpos.le (ENNReal.mul_ne_top hC hNg)
  have h1 : ∀ J : ℕ, ENNReal.ofReal (c * J) ≤ K * (J : ℝ≥0∞) ^ (p.toReal / 2) := by
    intro J
    refine (hlow J).trans ((H J (fun j => 2 ^ ((j : ℕ) + 1)) (fun j => by positivity)
      fun _ => g).trans ?_)
    have h2 : (signAvg fun ε : Fin J → Bool => N (∑ j, sgn (ε j) • g) ^ p.toReal)
        ≤ signAvg fun ε : Fin J → Bool => ‖∑ j, sgn (ε j)‖ₑ ^ p.toReal * N g ^ p.toReal := by
      refine signAvg_mono fun ε => ?_
      rw [← Finset.sum_smul, ← ENNReal.mul_rpow_of_nonneg _ _ hpos.le]
      exact ENNReal.rpow_le_rpow (hN _ _) hpos.le
    have h3 : (signAvg fun ε : Fin J → Bool => ‖∑ j, sgn (ε j)‖ₑ ^ p.toReal * N g ^ p.toReal)
        = (signAvg fun ε : Fin J → Bool => ‖∑ j, sgn (ε j)‖ₑ ^ p.toReal) * N g ^ p.toReal := by
      simp only [signAvg]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun ε _ => (mul_assoc _ _ _).symm
    calc _ ≤ C ^ p.toReal * ((J : ℝ≥0∞) ^ (p.toReal / 2) * N g ^ p.toReal) := by
          refine mul_le_mul_right (h2.trans ?_) _
          rw [h3]
          exact mul_le_mul_left (signAvg_sum_signs_le J hpos hr2.le) _
      _ = _ := by rw [hK, ENNReal.mul_rpow_of_nonneg _ _ hpos.le]; ring
  have hδ : 0 < 1 - p.toReal / 2 := by linarith
  have hlim := ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  obtain ⟨J, hJ, hJ1⟩ := ((hlim.eventually_gt_atTop K.toReal).and (eventually_ge_atTop 1)).exists
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  have h4 := h1 J
  rw [← ENNReal.ofReal_toReal hKt, ← ENNReal.ofReal_natCast J, ENNReal.ofReal_rpow_of_pos hJ0,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  simp only [Function.comp_apply] at hJ
  rw [Real.rpow_sub hJ0, Real.rpow_one, mul_div_assoc', lt_div_iff₀ (by positivity)] at hJ
  linarith

/-- In particular `R`-boundedness fails for `p < 2` for boundary data in every Besov space
`B^s_{p₀,q}(V)`, `s ∈ ℝ`. -/
theorem not_rBounded_besov [Nontrivial V] (χ : DyadicCutoff V) (s : ℝ) (p₀ : ℝ≥0∞) {q : ℝ≥0∞}
    (hq : q ≠ 0) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp2 : p < 2) {C : ℝ≥0∞} (hC : C ≠ ∞) :
    ¬ RBoundedWith (χ.besovNorm s p₀ q) p C := by
  obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
  have hE := energy_pos (V := V)
  refine not_rBounded (g := train e (fun _ => 0) 1) (χ.besovNorm_smul_le s p₀ q) ?_ ?_ hp hp2 hC
  · intro h
    have h1 := eLpNorm_two_train he (fun _ => 0) 1
    rw [h] at h1
    have h2 : eLpNorm (0 : 𝓢(V, ℂ)) 2 volume = 0 := eLpNorm_zero (p := 2) (μ := (volume : Measure V))
    rw [h2] at h1
    exact (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by simpa using hE))).ne h1
  · have h1 : (fun k : ℕ => ENNReal.ofReal (2 ^ ((k : ℝ) * s)) *
        eLpNorm (χ.piece k (train e (fun _ => 0) 1)) p₀ volume)
        = ({1} : Set ℕ).indicator fun _ =>
          ENNReal.ofReal (2 ^ s) * eLpNorm (packet (freq e 1) 0) p₀ volume := by
      ext k
      rw [piece_train χ he, Finset.Icc_self]
      by_cases hk : k = 1
      · subst hk; simp
      · rw [if_neg (by simpa using hk), Set.indicator_of_notMem (by simpa using hk)]
        simp
    rw [DyadicCutoff.besovNorm, h1]
    refine ((eLpNorm_indicator_const_le _ q (measurableSet_singleton 1).nullMeasurableSet).trans_lt
      ?_).ne
    rw [eNorm_eq_self]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ofReal_lt_top
      ((packet (freq e 1) 0).memLp p₀).eLpNorm_ne_top.lt_top) ?_
    simp

end PoissonBesovDichotomy
