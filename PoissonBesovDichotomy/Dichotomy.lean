import PoissonBesovDichotomy.LowerBound
import PoissonBesovDichotomy.Contraction

/-!
# Uniform bounds with the critical power of `⟨μ⟩`

For `s = 0` and `q > min (p, 2)` the operators `⟨μ⟩^(1/ρ) K_μ` are not uniformly bounded from
`B^0_{p,q}(V)` to `L^ρ((0, ∞); L^p(V))`; the norm grows at least like a power of `log μ`. For `s > 0`
they are uniformly bounded for all `q`.
-/

noncomputable section

open MeasureTheory Real FourierTransform SchwartzMap ENNReal Set Filter
open scoped Topology RealInnerProductSpace ComplexConjugate

namespace PoissonBesovDichotomy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Uniform boundedness, for `μ ≥ 0`, of `⟨μ⟩^(1/ρ) K_μ` from `B^s_{p,q}(V)` to
`L^ρ((0, ∞); L^p(V))`, tested on Schwartz functions. -/
def UniformBound (χ : DyadicCutoff V) (ρ : ℝ≥0∞) (s : ℝ) (p q : ℝ≥0∞) : Prop :=
  ∃ C : NNReal, ∀ μ : ℝ, 0 ≤ μ → ∀ g : 𝓢(V, ℂ),
    ENNReal.ofReal (bracket μ ^ (1 / ρ.toReal)) * mixedNorm ρ p (poisson μ g)
      ≤ C * χ.besovNorm s p q g

/-- A lower bound for the mixed norm from lower bounds at the heights `y ≤ 1/μ`. -/
theorem le_mixedNorm {ρ p : ℝ≥0∞} (hρ : ρ ≠ 0) (hp : p ≠ 0) (hp' : p ≠ ∞) {μ : ℝ} (hμ : 0 < μ)
    (g : 𝓢(V, ℂ)) {L : ℝ≥0∞} (hL : ∀ y ∈ Ioc 0 μ⁻¹, L ≤ eLpNorm (poisson μ g y) p volume) :
    L ≤ ENNReal.ofReal (bracket μ ^ (1 / ρ.toReal)) * mixedNorm ρ p (poisson μ g) := by
  have hμi : 0 < μ⁻¹ := inv_pos.2 hμ
  have hvol : (volume.restrict (Ioi (0 : ℝ))) (Ioc 0 μ⁻¹) = ENNReal.ofReal μ⁻¹ := by
    rw [Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.2 (fun y (hy : y ∈ Ioc 0 μ⁻¹) => hy.1), Real.volume_Ioc, sub_zero]
  have h1 : L * ENNReal.ofReal μ⁻¹ ^ (1 / ρ.toReal) ≤ mixedNorm ρ p (poisson μ g) := by
    have h := eLpNorm_indicator_const' (c := L) (p := ρ) (μ := volume.restrict (Ioi (0 : ℝ)))
      (measurableSet_Ioc (a := (0 : ℝ)) (b := μ⁻¹)).nullMeasurableSet
      (by rw [hvol]; simpa using hμ) hρ
    rw [hvol, eNorm_eq_self] at h
    rw [← h, mixedNorm]
    refine eLpNorm_mono_eNorm_ae
      ((measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [eNorm_eq_self, eNorm_eq_self]
    by_cases hy : y ∈ Ioc 0 μ⁻¹
    · rw [Set.indicator_of_mem hy]; exact hL y hy
    · rw [Set.indicator_of_notMem hy]; exact zero_le
  have hB : μ ≤ bracket μ := Real.le_sqrt_of_sq_le (by linarith)
  have h0 : 0 ≤ 1 / ρ.toReal := by positivity
  calc L = ENNReal.ofReal (μ ^ (1 / ρ.toReal)) * (L * ENNReal.ofReal μ⁻¹ ^ (1 / ρ.toReal)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hμi.le h0, mul_left_comm,
          ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hμ.le hμi.le,
          mul_inv_cancel₀ hμ.ne', Real.one_rpow, ENNReal.ofReal_one, mul_one]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hμ.le hB h0)) h1

theorem eLpNorm_profile_ne_zero [Nontrivial V] {p : ℝ≥0∞} (hp : p ≠ 0) :
    eLpNorm (profile V) p volume ≠ 0 := by
  intro h
  obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
  have h1 := (eLpNorm_eq_zero_iff hp).1 h
  have h2 : eLpNorm (profile V) 2 volume = 0 := (eLpNorm_eq_zero_iff two_ne_zero).2 h1
  have h3 := eLpNorm_two_train he (fun _ => 0) 1
  rw [train, Finset.Icc_self, Finset.sum_singleton, eLpNorm_packet, h2] at h3
  have := energy_pos (V := V)
  have h4 : 0 < ENNReal.ofReal √((1 : ℕ) * energy V) :=
    ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by simpa using this))
  exact h4.ne h3

/-- **Lower bound at the critical regularity.** For `1 < p < ∞` there is `c > 0` such that for all
`M ≥ 1` and `μ ≥ 2^M` some `g ≠ 0` satisfies
`⟨μ⟩^(1/ρ) ‖K_μ g‖ ≥ c M^(max (1/2, 1/p) - 1/q) ‖g‖_{B^0_{p,q}}`. -/
theorem critical_lower [Nontrivial V] (χ : DyadicCutoff V) {ρ p q : ℝ≥0∞} (hρ : ρ ≠ 0) (hp : 1 < p)
    (hp' : p ≠ ∞) (hq : q ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 1 ≤ M → ∀ μ : ℝ, 2 ^ M ≤ μ → ∃ g : 𝓢(V, ℂ),
      χ.besovNorm 0 p q g ≠ 0 ∧ χ.besovNorm 0 p q g ≠ ∞ ∧
      ENNReal.ofReal (c * (M : ℝ) ^ (max (1 / 2) (1 / p.toReal) - 1 / q.toReal)) *
          χ.besovNorm 0 p q g
        ≤ ENNReal.ofReal (bracket μ ^ (1 / ρ.toReal)) * mixedNorm ρ p (poisson μ g) := by
  obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨c, hc, z, h⟩ := train_lower he hp hp'
  set I : ℝ := (eLpNorm (profile V) p volume).toReal with hI
  have hIt : eLpNorm (profile V) p volume ≠ ∞ := ((profile V).memLp p).eLpNorm_ne_top
  have hIf : eLpNorm (profile V) p volume = ENNReal.ofReal I := (ENNReal.ofReal_toReal hIt).symm
  have hI0 : 0 < I := ENNReal.toReal_pos (eLpNorm_profile_ne_zero hp0) hIt
  refine ⟨c / I, by positivity, fun M hM μ hμ => ⟨train e z M, ?_, ?_, ?_⟩⟩
  all_goals have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  · rw [besovNorm_train χ he z hM p hq]
    refine mul_ne_zero (eLpNorm_profile_ne_zero hp0) (ENNReal.rpow_pos ?_ (natCast_ne_top M)).ne'
    exact_mod_cast hM
  · rw [besovNorm_train χ he z hM p hq]
    exact ENNReal.mul_ne_top hIt (ENNReal.rpow_ne_top_of_nonneg (by positivity) (natCast_ne_top M))
  · have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
    refine le_trans (le_of_eq ?_) (le_mixedNorm hρ hp0 hp' hμ0 (train e z M) (h M hM μ hμ))
    rw [besovNorm_train χ he z hM p hq, hIf, ← ENNReal.ofReal_natCast M,
      ENNReal.ofReal_rpow_of_pos hM0, ← ENNReal.ofReal_mul hI0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_sub hM0]
    field_simp

/-- The exponent in the lower bound is positive for `q > min (p, 2)`. -/
theorem exponent_pos {p q : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) (hq : min p 2 < q) :
    0 < max (1 / 2) (1 / p.toReal) - 1 / q.toReal := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp'
  have hpos : 0 < max (1 / 2) (1 / p.toReal) := lt_max_of_lt_left (by norm_num)
  by_cases hqt : q = ∞
  · simp [hqt, hpos]
  rw [sub_pos]
  rcases min_lt_iff.1 hq with h | h
  · refine lt_max_of_lt_right (one_div_lt_one_div_of_lt hp0 ?_)
    exact (ENNReal.toReal_lt_toReal hp' hqt).2 h
  · refine lt_max_of_lt_left (one_div_lt_one_div_of_lt two_pos ?_)
    simpa using (ENNReal.toReal_lt_toReal ofNat_ne_top hqt).2 h

/-- **Logarithmic growth at `s = 0`.** For `1 < p < ∞` and `q > min (p, 2)` the norm of
`⟨μ⟩^(1/ρ) K_μ` on `B^0_{p,q}` is at least `c (log₂ μ)^(max (1/2, 1/p) - 1/q)`, `μ ≥ 2`. -/
theorem critical_log_growth [Nontrivial V] (χ : DyadicCutoff V) {ρ p q : ℝ≥0∞} (hρ : ρ ≠ 0)
    (hp : 1 < p) (hp' : p ≠ ∞) (hq : min p 2 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : ℝ, 2 ≤ μ → ∃ g : 𝓢(V, ℂ),
      χ.besovNorm 0 p q g ≠ 0 ∧ χ.besovNorm 0 p q g ≠ ∞ ∧
      ENNReal.ofReal (c * Real.logb 2 μ ^ (max (1 / 2) (1 / p.toReal) - 1 / q.toReal)) *
          χ.besovNorm 0 p q g
        ≤ ENNReal.ofReal (bracket μ ^ (1 / ρ.toReal)) * mixedNorm ρ p (poisson μ g) := by
  have hq0 : q ≠ 0 := (lt_of_le_of_lt zero_le hq).ne'
  set δ := max (1 / 2) (1 / p.toReal) - 1 / q.toReal with hδ
  have hδ0 : 0 < δ := exponent_pos hp hp' hq
  obtain ⟨c, hc, h⟩ := critical_lower χ (ρ := ρ) (q := q) hρ hp hp' hq0
  refine ⟨c * (1 / 2) ^ δ, by positivity, fun μ hμ => ?_⟩
  have hμ0 : 0 < μ := by linarith
  have hlog : 1 ≤ Real.logb 2 μ := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hμ0]; simpa using hμ
  set M := ⌊Real.logb 2 μ⌋₊ with hM
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hlog)
  have hM2 : (2 : ℝ) ^ M ≤ μ := by
    rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le one_lt_two hμ0]
    exact Nat.floor_le (by linarith)
  have hM3 : 1 / 2 * Real.logb 2 μ ≤ M := by
    have h1 := Nat.lt_floor_add_one (Real.logb 2 μ)
    have h2 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    rw [← hM] at h1
    linarith
  obtain ⟨g, h1, h2, h3⟩ := h M hM1 μ hM2
  refine ⟨g, h1, h2, le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) h3⟩
  rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by linarith)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hM3 hδ0.le) hc.le

/-- **Failure of the uniform bound at `s = 0`**, for `1 < p < ∞` and `q > min (p, 2)`; in particular
for `q = p > 2`. -/
theorem not_uniformBound_zero [Nontrivial V] (χ : DyadicCutoff V) {ρ p q : ℝ≥0∞} (hρ : ρ ≠ 0)
    (hp : 1 < p) (hp' : p ≠ ∞) (hq : min p 2 < q) : ¬ UniformBound χ ρ 0 p q := by
  rintro ⟨C, hC⟩
  have hq0 : q ≠ 0 := (lt_of_le_of_lt zero_le hq).ne'
  have hδ0 := exponent_pos hp hp' hq
  obtain ⟨c, hc, h⟩ := critical_lower χ (ρ := ρ) (q := q) hρ hp hp' hq0
  have hlim := ((tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  obtain ⟨M, hM, hM1⟩ := ((hlim.eventually_gt_atTop (C : ℝ)).and (eventually_ge_atTop 1)).exists
  obtain ⟨g, h1, h2, h3⟩ := h M hM1 (2 ^ M) le_rfl
  have h4 := h3.trans (hC (2 ^ M) (by positivity) g)
  rw [ENNReal.mul_le_mul_iff_left h1 h2, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff C.coe_nonneg] at h4
  exact absurd h4 (not_le.2 hM)

/-- **Uniform bound for `s > 0`**, for all `1 ≤ p < ∞` and `1 ≤ q ≤ ∞`. -/
theorem uniformBound_of_pos (χ : DyadicCutoff V) {ρ p q : ℝ≥0∞} {s : ℝ} (hs : 0 < s) (hρ : 1 ≤ ρ)
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (hq : 1 ≤ q) : UniformBound χ ρ s p q := by
  obtain ⟨C, hC⟩ := χ.embedding_of_pos hs hp hq
  exact ⟨C, fun μ _ g => (mixedNorm_poisson_le μ g hρ hp hp').trans (hC g)⟩

/-- Uniform bound for `s = 0` and `q = 1`. -/
theorem uniformBound_zero_one (χ : DyadicCutoff V) {ρ p : ℝ≥0∞} (hρ : 1 ≤ ρ) (hp : 1 ≤ p)
    (hp' : p ≠ ∞) : UniformBound χ ρ 0 p 1 :=
  ⟨1, fun μ _ g => by
    simpa using (mixedNorm_poisson_le μ g hρ hp hp').trans (χ.embedding_zero_one hp g)⟩

/-- Uniform bound for `s = 0`, `p = 2` and `q ≤ 2`. -/
theorem uniformBound_zero_two (χ : DyadicCutoff V) {ρ q : ℝ≥0∞} (hρ : 1 ≤ ρ) (hq : 1 ≤ q)
    (hq2 : q ≤ 2) : UniformBound χ ρ 0 2 q :=
  ⟨2, fun μ _ g =>
    (mixedNorm_poisson_le μ g hρ one_le_two ofNat_ne_top).trans (χ.embedding_two hq hq2 g)⟩

/-- **The dichotomy for `p = 2`**: for `s ≥ 0` the bound is uniform if and only if `s > 0` or
`q ≤ 2`. -/
theorem uniformBound_two_iff [Nontrivial V] (χ : DyadicCutoff V) {ρ q : ℝ≥0∞} {s : ℝ} (hs : 0 ≤ s)
    (hρ : 1 ≤ ρ) (hq : 1 ≤ q) : UniformBound χ ρ s 2 q ↔ 0 < s ∨ q ≤ 2 := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have h0 : s = 0 := le_antisymm hcon.1 hs
    subst h0
    exact not_uniformBound_zero χ (lt_of_lt_of_le one_pos hρ).ne' one_lt_two ofNat_ne_top
      (by simpa using hcon.2) h
  · rintro (h | h)
    · exact uniformBound_of_pos χ h hρ one_le_two ofNat_ne_top hq
    · rcases hs.eq_or_lt with h0 | h0
      · subst h0; exact uniformBound_zero_two χ hρ hq h
      · exact uniformBound_of_pos χ h0 hρ one_le_two ofNat_ne_top hq

/-- **The dichotomy for `q = p > 2`**, the case of boundary data in `B^s_{p,p}`: for `s ≥ 0` the
bound is uniform if and only if `s > 0`. -/
theorem uniformBound_diagonal_iff [Nontrivial V] (χ : DyadicCutoff V) {ρ p : ℝ≥0∞} {s : ℝ}
    (hs : 0 ≤ s) (hρ : 1 ≤ ρ) (hp : 2 < p) (hp' : p ≠ ∞) : UniformBound χ ρ s p p ↔ 0 < s := by
  have hp1 : 1 < p := ENNReal.one_lt_two.trans hp
  refine ⟨fun h => ?_, fun h => uniformBound_of_pos χ h hρ hp1.le hp' hp1.le⟩
  rcases hs.eq_or_lt with h0 | h0
  · subst h0
    exact absurd h (not_uniformBound_zero χ (lt_of_lt_of_le one_pos hρ).ne' hp1 hp'
      (min_lt_of_right_lt hp))
  · exact h0

/-- The dichotomy in the norm of `L^p` of the half-space: for `2 < p < ∞` and `s ≥ 0` the operators
`⟨μ⟩^(1/p) K_μ` are uniformly bounded from `B^s_{p,p}(V)` to `L^p(V × (0, ∞))` if and only if
`s > 0`. -/
theorem halfSpace_diagonal_iff [Nontrivial V] (χ : DyadicCutoff V) {p : ℝ≥0∞} {s : ℝ} (hs : 0 ≤ s)
    (hp : 2 < p) (hp' : p ≠ ∞) :
    (∃ C : NNReal, ∀ μ : ℝ, 0 ≤ μ → ∀ g : 𝓢(V, ℂ),
      ENNReal.ofReal (bracket μ ^ (1 / p.toReal)) * halfSpaceNorm p (poisson μ g)
        ≤ C * χ.besovNorm s p p g) ↔ 0 < s := by
  have hp1 : 1 < p := ENNReal.one_lt_two.trans hp
  rw [← uniformBound_diagonal_iff χ hs hp1.le hp hp', UniformBound]
  simp_rw [mixedNorm_self _ _ (zero_lt_one.trans hp1).ne' hp']

end PoissonBesovDichotomy
