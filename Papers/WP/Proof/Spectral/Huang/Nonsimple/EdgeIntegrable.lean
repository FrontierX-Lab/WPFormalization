import Papers.WP.Proof.Spectral.Huang.Nonsimple.ActualEdgeBox
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open Set MeasureTheory

lemma edgeBox_finite {k:ℕ}(p:CarrierPattern k)(T:ℝ) : volume (edgeBox p T)≠⊤ := by
  rw [edgeBox_volume]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

lemma edgeBox_real_volume {k:ℕ}(p:CarrierPattern k)(T:ℝ)(hT:0 ≤ T) :
    (volume (edgeBox p T)).toReal=(2*T)^(Fintype.card p.Edge) := by
  rw [edgeBox_volume,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by linarith)]

lemma edgeSupport_finite {k:ℕ}(p:CarrierPattern k)(T:ℝ) : volume (edgeSupport p T)≠⊤ := by
  apply ne_of_lt
  exact (measure_mono (edgeSupport_subset_box p T)).trans_lt (lt_top_iff_ne_top.mpr (edgeBox_finite p T))

lemma edgeSupport_real_volume_le {k:ℕ}(p:CarrierPattern k)(T:ℝ)(hT:0 ≤ T) :
    (volume (edgeSupport p T)).toReal ≤ (2*T)^(Fintype.card p.Edge) := by
  have h := ENNReal.toReal_mono (edgeBox_finite p T) (measure_mono (edgeSupport_subset_box p T))
  rwa [edgeBox_real_volume p T hT] at h

lemma edgeBox_measurable {k:ℕ}(p:CarrierPattern k)(T:ℝ) : MeasurableSet (edgeBox p T) :=
  MeasurableSet.univ_pi (fun _=>measurableSet_Icc)

/-- Genuine integrability and the quantitative signed integral estimate for a
measurable function supported in the actual edge box. A junk integral is not
used to stand in for an integrability proof. -/
theorem integrable_bounded_edge_box {k:ℕ}(p:CarrierPattern k)(T M:ℝ)(hT:0 ≤ T)
    (f:(p.Edge→ℝ)→ℝ)(hf:AEStronglyMeasurable f volume)
    (hb:∀y,|f y| ≤ M)(hz:∀y,y∉edgeBox p T → f y=0) :
    Integrable f volume ∧ |∫y,f y| ≤ M*(2*T)^(Fintype.card p.Edge) := by
  have hc : IntegrableOn (fun _ : p.Edge→ℝ=>M) (edgeBox p T) volume :=
    integrableOn_const (edgeBox_finite p T)
  have hm : AEStronglyMeasurable f (volume.restrict (edgeBox p T)) :=
    hf.mono_measure Measure.restrict_le_self
  have hi : IntegrableOn f (edgeBox p T) volume := by
    apply hc.mono' hm
    exact Filter.Eventually.of_forall fun y=>by simpa only [Real.norm_eq_abs] using hb y
  refine ⟨hi.integrable_of_forall_notMem_eq_zero hz,?_⟩
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have he := norm_setIntegral_le_of_norm_le_const (f:=f) (μ:=volume) (s:=edgeBox p T)
    (lt_top_iff_ne_top.mpr (edgeBox_finite p T))
    (fun y hy=>by simpa only [Real.norm_eq_abs] using hb y)
  simpa only [Real.norm_eq_abs,Measure.real,edgeBox_real_volume p T hT] using he

end WP.V5.Spectral.RetainedProof
