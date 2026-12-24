import Papers.WP.Proof.Spectral.Huang.Nonsimple.ActualEdgeBox

noncomputable section
namespace WP.V5.Spectral.RecordsProof
open WP.V5.Spectral.RetainedProof MeasureTheory ENNReal

/-- The actual positive edge-length domain, including paired slots with their
true multiplicity, has the literal source volume bound. The ENNReal form
retains finiteness explicitly. -/
theorem edge_support_volume {k : ℕ} (p : CarrierPattern k) (T : ℝ) (hT : 0 ≤ T) :
    volume (edgeSupport p T) ≤ ENNReal.ofReal ((1+2*T)^k) := by
  calc
    _ ≤ volume (edgeBox p T) := measure_mono (edgeSupport_subset_box p T)
    _ = ENNReal.ofReal ((2*T)^(Fintype.card p.Edge)) := by
      rw [edgeBox_volume,ENNReal.ofReal_pow (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal <|
      (pow_le_pow_left₀ (by positivity) (by linarith : 2*T ≤ 1+2*T) _).trans
        (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 1+2*T) (actual_edge_card_le p))

lemma edge_support_volume_ne_top {k : ℕ} (p : CarrierPattern k) (T : ℝ) (hT : 0 ≤ T) :
    volume (edgeSupport p T) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (edge_support_volume p T hT)

lemma edge_support_volume_real {k : ℕ} (p : CarrierPattern k) (T : ℝ) (hT : 0 ≤ T) :
    (volume (edgeSupport p T)).toReal ≤ (1+2*T)^k := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (edge_support_volume p T hT)
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (1+2*T)^k)] using h
end WP.V5.Spectral.RecordsProof
