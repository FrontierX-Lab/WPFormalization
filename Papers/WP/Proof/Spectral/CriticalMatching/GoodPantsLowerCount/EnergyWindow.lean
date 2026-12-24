import Papers.WP.Proof.Spectral.Hecke.Scalar.WaistProfileBasics
import Papers.WP.Proof.Spectral.Targets.HeckeModelIntensity

/-! The lower-count window uses the very same literal Hecke modelEnergy.
All properties follow from the existing exact Soares scalar producer; there
is no arbitrary energy function, energy-identification field or new leaf. -/
noncomputable section
set_option maxHeartbeats 0
set_option autoImplicit false
namespace WP.V5.Stage1.GoodPantsLowerCount
open Set Filter Real WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.HeckeScalarProof
open scoped _root_.Topology

lemma modelEnergy_eq_quarter_sub_waistProfile (s : ℝ) :
    modelEnergy s=1/4-waistProfile s := by
  change heckeExponent (2*cosh (s/4))*(1-heckeExponent (2*cosh (s/4))) =
    1/4-(heckeExponent (2*cosh (s/4))-1/2)^2
  ring

lemma modelEnergy_continuousOn : ContinuousOn modelEnergy (Ici (0:ℝ)) := by
  have hf : ContinuousOn (fun s : ℝ => (1/4:ℝ)-waistProfile s) (Ici 0) :=
    continuousOn_const.sub waistProfile_continuousOn
  exact hf.congr (fun s _ => modelEnergy_eq_quarter_sub_waistProfile s)

lemma modelEnergy_strictMonoOn : StrictMonoOn modelEnergy (Ici (0:ℝ)) := by
  intro s hs t ht hst
  have h := waistProfile_strictAntiOn hs ht hst
  rw [modelEnergy_eq_quarter_sub_waistProfile,modelEnergy_eq_quarter_sub_waistProfile]
  linarith

lemma modelEnergy_at_zero : modelEnergy 0=0 := by
  rw [modelEnergy_eq_quarter_sub_waistProfile,waistProfile_at_zero]
  ring

lemma modelEnergy_positive (s : ℝ) (hs : 0<s) : 0 < modelEnergy s := by
  have h := modelEnergy_strictMonoOn (show (0:ℝ) ∈ Set.Ici 0 by simp) hs.le hs
  rwa [modelEnergy_at_zero] at h

lemma modelEnergy_below_quarter (s : ℝ) : modelEnergy s<1/4 := by
  rw [modelEnergy_eq_quarter_sub_waistProfile]
  exact sub_lt_self _ (waistProfile_positive s)

lemma modelEnergy_range : ModelEnergyRange :=
  fun s => ⟨modelEnergy_positive s.val s.property,modelEnergy_below_quarter s.val⟩

lemma modelEnergy_tendsto_quarter : Tendsto modelEnergy atTop (𝓝 (1/4:ℝ)) := by
  have h := (tendsto_const_nhds (x := (1/4:ℝ))).sub waistProfile_tendsto_zero
  simp only [sub_zero] at h
  exact h.congr (fun s => (modelEnergy_eq_quarter_sub_waistProfile s).symm)

/-- The positive source window is chosen from the actual compact waist lower
endpoint and the given threshold buffer. It is uniform in every selected waist. -/
lemma modelEnergy_compact_buffer (d t η : ℝ) (hd : 0 < d) (hη : 0 < η) :
    0 < min (modelEnergy d) η ∧
    ∀ s : ℝ, d ≤ s → modelEnergy s ≤ t - η →
      modelEnergy s ∈ Set.Icc (min (modelEnergy d) η) (t - min (modelEnergy d) η) := by
  refine ⟨lt_min (modelEnergy_positive d hd) hη,?_⟩
  intro s hds hst
  have hmono : modelEnergy d ≤ modelEnergy s :=
    modelEnergy_strictMonoOn.monotoneOn hd.le (hd.le.trans hds) hds
  constructor
  · exact (min_le_left _ _).trans hmono
  · exact hst.trans (sub_le_sub_left (min_le_right _ _) t)

/-- The deterministic physical waist cutoff below the actual quarter endpoint.
It is obtained from the literal model energy, not supplied as a field. -/
lemma modelEnergy_bounded_waists (t : ℝ) (ht : t < 1/4) :
    ∃ S : ℝ, 0 < S ∧ ∀ s : ℝ, modelEnergy s ≤ t → s ≤ S := by
  have he : ∀ᶠ s : ℝ in atTop, t < modelEnergy s :=
    modelEnergy_tendsto_quarter.eventually (eventually_gt_nhds ht)
  obtain ⟨a,ha⟩ := eventually_atTop.1 he
  refine ⟨max a 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro s hst
  by_contra hs
  have has : a ≤ s := (le_max_left a 1).trans (le_of_lt (lt_of_not_ge hs))
  exact (not_lt_of_ge hst) (ha s has)

end WP.V5.Stage1.GoodPantsLowerCount
