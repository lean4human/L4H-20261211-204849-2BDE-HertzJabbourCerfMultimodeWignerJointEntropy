import Target
import WignerSelectedCertificate

open MeasureTheory WignerEntropy

theorem WignerEntropy.frozen_disproof_of_selected_bound
    (hsmall : (∫⁻ z : ℝ × ℝ,
      ENNReal.ofReal (selectedDensity z * Real.log (Real.pi⁻¹ / selectedDensity z))) < 1) :
    ¬ wishpool_target_prop := by
  intro h
  have hpos (z : OneMode × OneMode) : 0 ≤ frozenMix z :=
    (frozenMix_eq z).symm ▸ (selectedDensity_pos (phaseEquiv z)).le
  have hbad := h 1 (by decide) 1 (by norm_num) weight waveSelected weight_summable weight_nonneg
    sum_weight waveSelected_measurable waveSelected_normalized
  have horder : (1 : ENNReal) ≤ ∫⁻ z : OneMode × OneMode,
      ENNReal.ofReal (frozenMix z * Real.log (Real.pi⁻¹ / frozenMix z)) := by
    simpa only [frozenMix, frozenPure, div_one, mul_one, pow_one, Nat.cast_one] using
      hbad (by simpa only [frozenMix, frozenPure, div_one, mul_one, pow_one] using hpos)
  simp only [frozenMix_eq] at horder
  have hchange := phasePreserves.lintegral_comp_emb phaseEquiv.measurableEmbedding
    (fun z => ENNReal.ofReal (selectedDensity z * Real.log (Real.pi⁻¹ / selectedDensity z)))
  exact (not_le_of_gt hsmall) (hchange ▸ horder)

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  WignerEntropy.frozen_disproof_of_selected_bound WignerEntropy.selected_lintegral_lt_one
