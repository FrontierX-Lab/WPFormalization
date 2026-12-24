import Papers.WP.Proof.Spectral.Hecke.Profile.HeckeScalarBasics

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeProfileProof
open Set Filter Real MeasureTheory WP.V5.Task2.CriticalMoving
open scoped Topology ENNReal

lemma edge_coordinate_ge_two (y : ℝ) (hy : 0 ≤ y) : 2 ≤ sqrt (4+y) := by
  calc
    (2:ℝ)=sqrt 4 := by norm_num
    _ ≤ sqrt (4+y) := sqrt_le_sqrt (by linarith)

lemma edge_coordinate_strictMonoOn : StrictMonoOn (fun y : ℝ=>sqrt (4+y)) (Ici 0) := by
  intro u hu v _ huv
  exact sqrt_lt_sqrt (by linarith [show 0 ≤ u from hu]) (by linarith)

lemma edgeProfile_continuousOn : ContinuousOn edgeProfile (Ici (0:ℝ)) := by
  apply heckeDeficit_continuousOn.comp (continuous_sqrt.comp (continuous_const.add continuous_id)).continuousOn
  intro y hy
  exact edge_coordinate_ge_two y hy

lemma edgeProfile_strictAntiOn : StrictAntiOn edgeProfile (Ici (0:ℝ)) := by
  intro u hu v hv huv
  exact heckeDeficit_strictAntiOn (edge_coordinate_ge_two u hu) (edge_coordinate_ge_two v hv)
    (edge_coordinate_strictMonoOn hu hv huv)

lemma edgeProfile_at_zero : edgeProfile 0=1/4 := by
  change heckeDeficit (sqrt (4+0))=1/4
  rw [add_zero,show sqrt (4:ℝ)=2 by norm_num]
  exact heckeDeficit_at_two

lemma edgeProfile_tendsto_zero : Tendsto edgeProfile atTop (𝓝 0) := by
  have hc : Tendsto (fun y : ℝ=>4+y) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  exact heckeDeficit_tendsto_zero.comp (tendsto_sqrt_atTop.comp hc)

lemma edgeProfile_bounds (y : ℝ) (hy : 0 ≤ y) :
    0<edgeProfile y ∧ edgeProfile y ≤ 1/4 :=
  heckeDeficit_bounds_closed _ (edge_coordinate_ge_two y hy)

lemma edgeProfileTailMeasure_finite (t : ℝ) (ht : 0<t) : edgeProfileTailMeasure t<⊤ := by
  have he : ∀ᶠ y : ℝ in atTop,edgeProfile y<t :=
    (tendsto_order.mp edgeProfile_tendsto_zero).2 t ht
  obtain ⟨N,hN⟩:=eventually_atTop.mp he
  have hs : {y : ℝ | 0 ≤ y ∧ t ≤ edgeProfile y}⊆Icc 0 (max N 0) := by
    intro y hy
    refine ⟨hy.1,?_⟩
    by_contra! hh
    have hn : N ≤ y := le_trans (le_max_left N 0) (le_of_lt hh)
    exact (not_lt_of_ge hy.2) (hN y hn)
  unfold edgeProfileTailMeasure
  exact lt_of_le_of_lt (measure_mono hs) (by rw [Real.volume_Icc];exact ENNReal.ofReal_lt_top)

end WP.V5.Spectral.HeckeProfileProof
