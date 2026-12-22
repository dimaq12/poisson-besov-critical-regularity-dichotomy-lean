import PoissonBesovDichotomy

-- Poisson (17 declarations)
#print axioms PoissonBesovDichotomy.bracket
#print axioms PoissonBesovDichotomy.one_le_bracket
#print axioms PoissonBesovDichotomy.bracket_pos
#print axioms PoissonBesovDichotomy.tau
#print axioms PoissonBesovDichotomy.continuous_tau
#print axioms PoissonBesovDichotomy.bracket_le_tau
#print axioms PoissonBesovDichotomy.tau_pos
#print axioms PoissonBesovDichotomy.poisson
#print axioms PoissonBesovDichotomy.integrable_poisson_symbol
#print axioms PoissonBesovDichotomy.poisson_zero
#print axioms PoissonBesovDichotomy.continuous_poisson
#print axioms PoissonBesovDichotomy.stronglyMeasurable_poisson
#print axioms PoissonBesovDichotomy.integral_poisson_mul_conj
#print axioms PoissonBesovDichotomy.mixedNorm
#print axioms PoissonBesovDichotomy.halfSpaceNorm
#print axioms PoissonBesovDichotomy.aemeasurable_eLpNorm_poisson
#print axioms PoissonBesovDichotomy.mixedNorm_self

-- Besov (18 declarations)
#print axioms PoissonBesovDichotomy.DyadicCutoff
#print axioms PoissonBesovDichotomy.nonempty_dyadicCutoff
#print axioms PoissonBesovDichotomy.DyadicCutoff.dil
#print axioms PoissonBesovDichotomy.DyadicCutoff.phi
#print axioms PoissonBesovDichotomy.DyadicCutoff.dil_eq_one
#print axioms PoissonBesovDichotomy.DyadicCutoff.dil_eq_zero
#print axioms PoissonBesovDichotomy.DyadicCutoff.dil_smooth
#print axioms PoissonBesovDichotomy.DyadicCutoff.dil_hasCompactSupport
#print axioms PoissonBesovDichotomy.DyadicCutoff.dil_temperate
#print axioms PoissonBesovDichotomy.DyadicCutoff.phi_temperate
#print axioms PoissonBesovDichotomy.DyadicCutoff.sum_phi
#print axioms PoissonBesovDichotomy.DyadicCutoff.phi_eq_one
#print axioms PoissonBesovDichotomy.DyadicCutoff.phi_eq_zero
#print axioms PoissonBesovDichotomy.DyadicCutoff.piece
#print axioms PoissonBesovDichotomy.DyadicCutoff.fourier_piece
#print axioms PoissonBesovDichotomy.DyadicCutoff.besovNorm
#print axioms PoissonBesovDichotomy.DyadicCutoff.piece_smul
#print axioms PoissonBesovDichotomy.DyadicCutoff.besovNorm_smul_le

-- Subordination (13 declarations)
#print axioms PoissonBesovDichotomy.erfPrim
#print axioms PoissonBesovDichotomy.hasDerivAt_erfPrim
#print axioms PoissonBesovDichotomy.tendsto_erfPrim_atTop
#print axioms PoissonBesovDichotomy.erfPrim_neg
#print axioms PoissonBesovDichotomy.tendsto_erfPrim_atBot
#print axioms PoissonBesovDichotomy.stableDensity
#print axioms PoissonBesovDichotomy.stableDensity_nonneg
#print axioms PoissonBesovDichotomy.measurable_stableDensity
#print axioms PoissonBesovDichotomy.subPrim
#print axioms PoissonBesovDichotomy.hasDerivAt_subPrim
#print axioms PoissonBesovDichotomy.tendsto_subPrim_atTop
#print axioms PoissonBesovDichotomy.tendsto_subPrim_zero
#print axioms PoissonBesovDichotomy.subordination

-- Contraction (9 declarations)
#print axioms PoissonBesovDichotomy.heatKernel
#print axioms PoissonBesovDichotomy.heatKernel_nonneg
#print axioms PoissonBesovDichotomy.lintegral_heatKernel
#print axioms PoissonBesovDichotomy.heat_formula
#print axioms PoissonBesovDichotomy.poisson_eq_integral
#print axioms PoissonBesovDichotomy.eLpNorm_le_of_kernel
#print axioms PoissonBesovDichotomy.eLpNorm_poisson_le
#print axioms PoissonBesovDichotomy.lintegral_exp_neg
#print axioms PoissonBesovDichotomy.mixedNorm_poisson_le

-- Embedding (14 declarations)
#print axioms PoissonBesovDichotomy.eLpNorm_fourier_two
#print axioms PoissonBesovDichotomy.lintegral_eNorm_sq_fourier
#print axioms PoissonBesovDichotomy.DyadicCutoff.partialSum
#print axioms PoissonBesovDichotomy.DyadicCutoff.fourier_partialSum
#print axioms PoissonBesovDichotomy.DyadicCutoff.fourierInv_fourier_apply
#print axioms PoissonBesovDichotomy.DyadicCutoff.tendsto_partialSum
#print axioms PoissonBesovDichotomy.DyadicCutoff.eLpNorm_le_tsum
#print axioms PoissonBesovDichotomy.DyadicCutoff.term_le_besovNorm
#print axioms PoissonBesovDichotomy.DyadicCutoff.embedding_of_pos
#print axioms PoissonBesovDichotomy.DyadicCutoff.embedding_zero_one
#print axioms PoissonBesovDichotomy.DyadicCutoff.exists_phi_add
#print axioms PoissonBesovDichotomy.DyadicCutoff.eLpNorm_two_sq_le
#print axioms PoissonBesovDichotomy.DyadicCutoff.tsum_sq_le_besovNorm
#print axioms PoissonBesovDichotomy.DyadicCutoff.embedding_two

-- Packets (26 declarations)
#print axioms PoissonBesovDichotomy.bump
#print axioms PoissonBesovDichotomy.packetHatFun
#print axioms PoissonBesovDichotomy.packetHatFun_contDiff
#print axioms PoissonBesovDichotomy.bump_eq_zero
#print axioms PoissonBesovDichotomy.packetHatFun_hasCompactSupport
#print axioms PoissonBesovDichotomy.packetHat
#print axioms PoissonBesovDichotomy.packet
#print axioms PoissonBesovDichotomy.fourier_packet
#print axioms PoissonBesovDichotomy.profile
#print axioms PoissonBesovDichotomy.packet_apply
#print axioms PoissonBesovDichotomy.norm_packet
#print axioms PoissonBesovDichotomy.eLpNorm_packet
#print axioms PoissonBesovDichotomy.freq
#print axioms PoissonBesovDichotomy.norm_mem_of_packetHatFun_ne
#print axioms PoissonBesovDichotomy.train
#print axioms PoissonBesovDichotomy.fourier_train
#print axioms PoissonBesovDichotomy.norm_le_of_fourier_train_ne
#print axioms PoissonBesovDichotomy.piece_train
#print axioms PoissonBesovDichotomy.besovNorm_train
#print axioms PoissonBesovDichotomy.energy
#print axioms PoissonBesovDichotomy.energy_pos
#print axioms PoissonBesovDichotomy.norm_packetHatFun
#print axioms PoissonBesovDichotomy.norm_sq_fourier_train
#print axioms PoissonBesovDichotomy.integrable_bump_sq
#print axioms PoissonBesovDichotomy.integral_norm_sq_fourier_train
#print axioms PoissonBesovDichotomy.eLpNorm_two_train

-- LowerBound (25 declarations)
#print axioms PoissonBesovDichotomy.integrable_pairing
#print axioms PoissonBesovDichotomy.pairing_lower
#print axioms PoissonBesovDichotomy.tau_mul_le
#print axioms PoissonBesovDichotomy.lower_of_duality
#print axioms PoissonBesovDichotomy.exists_sum_le
#print axioms PoissonBesovDichotomy.exists_profile_decay
#print axioms PoissonBesovDichotomy.exists_train_bound
#print axioms PoissonBesovDichotomy.exists_dual_bound_separated
#print axioms PoissonBesovDichotomy.separated_lower
#print axioms PoissonBesovDichotomy.bumpConv
#print axioms PoissonBesovDichotomy.packetHatFun_zero
#print axioms PoissonBesovDichotomy.selfConv
#print axioms PoissonBesovDichotomy.bumpConv_apply
#print axioms PoissonBesovDichotomy.continuous_selfConv
#print axioms PoissonBesovDichotomy.selfConv_nonneg
#print axioms PoissonBesovDichotomy.selfConv_zero
#print axioms PoissonBesovDichotomy.tripleEnergy
#print axioms PoissonBesovDichotomy.integrable_bump_mul_selfConv
#print axioms PoissonBesovDichotomy.tripleEnergy_pos
#print axioms PoissonBesovDichotomy.localTrain
#print axioms PoissonBesovDichotomy.localTrain_apply
#print axioms PoissonBesovDichotomy.fourier_localTrain
#print axioms PoissonBesovDichotomy.local_lower
#print axioms PoissonBesovDichotomy.exists_dual_bound_local
#print axioms PoissonBesovDichotomy.train_lower

-- Dichotomy (13 declarations)
#print axioms PoissonBesovDichotomy.UniformBound
#print axioms PoissonBesovDichotomy.le_mixedNorm
#print axioms PoissonBesovDichotomy.eLpNorm_profile_ne_zero
#print axioms PoissonBesovDichotomy.critical_lower
#print axioms PoissonBesovDichotomy.exponent_pos
#print axioms PoissonBesovDichotomy.critical_log_growth
#print axioms PoissonBesovDichotomy.not_uniformBound_zero
#print axioms PoissonBesovDichotomy.uniformBound_of_pos
#print axioms PoissonBesovDichotomy.uniformBound_zero_one
#print axioms PoissonBesovDichotomy.uniformBound_zero_two
#print axioms PoissonBesovDichotomy.uniformBound_two_iff
#print axioms PoissonBesovDichotomy.uniformBound_diagonal_iff
#print axioms PoissonBesovDichotomy.halfSpace_diagonal_iff

-- Rademacher (18 declarations)
#print axioms PoissonBesovDichotomy.sgn
#print axioms PoissonBesovDichotomy.sgn_not
#print axioms PoissonBesovDichotomy.norm_sgn
#print axioms PoissonBesovDichotomy.signAvg
#print axioms PoissonBesovDichotomy.sum_weights
#print axioms PoissonBesovDichotomy.signAvg_mono
#print axioms PoissonBesovDichotomy.flipOthers
#print axioms PoissonBesovDichotomy.flipOthers_involutive
#print axioms PoissonBesovDichotomy.coeff_le_signAvg
#print axioms PoissonBesovDichotomy.flipOne
#print axioms PoissonBesovDichotomy.flipOne_involutive
#print axioms PoissonBesovDichotomy.sum_norm_sq_signs
#print axioms PoissonBesovDichotomy.signAvg_sum_signs_le
#print axioms PoissonBesovDichotomy.exists_lower_single
#print axioms PoissonBesovDichotomy.RBoundedWith
#print axioms PoissonBesovDichotomy.rademacher_lower
#print axioms PoissonBesovDichotomy.not_rBounded
#print axioms PoissonBesovDichotomy.not_rBounded_besov
