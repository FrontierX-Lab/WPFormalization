import Papers.WP.Proof.Spectral.CriticalMatching.GoodPantsLowerCount.EnergyWindow
import Mathlib.Topology.Order.MonotoneContinuity

/-! The literal Hecke energy, including zero, is a homeomorphism from the
physical nonnegative waist line onto the ORIGINAL low-energy carrier. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.PantsEnergy
open Set Filter
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.GoodPantsLowerCount
open scoped Topology NNReal

def energyMap (s : ℝ≥0) : ActualOperator.LowEnergy :=
  ⟨modelEnergy s, by
    refine ⟨?_,modelEnergy_below_quarter s⟩
    have h := modelEnergy_strictMonoOn.monotoneOn
      (show (0:ℝ) ∈ Ici 0 by simp) s.property s.property
    rw [modelEnergy_at_zero] at h
    exact h⟩

lemma energyMap_strictMono : StrictMono energyMap := by
  intro s t hst
  exact modelEnergy_strictMonoOn s.property t.property hst

lemma energyMap_surjective : Function.Surjective energyMap := by
  intro t
  obtain ⟨a,ha⟩ := eventually_atTop.1
    (modelEnergy_tendsto_quarter.eventually (eventually_gt_nhds t.property.2))
  let b := max a 1
  have hb : (0:ℝ) ≤ b := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_right _ _)
  have hbt : t.val < modelEnergy b := ha b (le_max_left _ _)
  obtain ⟨s,hs,hst⟩ := intermediate_value_Icc hb
    (modelEnergy_continuousOn.mono (fun _ hx => hx.1))
    (show t.val ∈ Icc (modelEnergy 0) (modelEnergy b) by
      rw [modelEnergy_at_zero];exact ⟨t.property.1,hbt.le⟩)
  exact ⟨⟨s,hs.1⟩,Subtype.ext hst⟩

def energyOrderIso : ℝ≥0 ≃o ActualOperator.LowEnergy :=
  energyMap_strictMono.orderIsoOfSurjective energyMap energyMap_surjective

def energyHomeomorph : ℝ≥0 ≃ₜ ActualOperator.LowEnergy :=
  energyOrderIso.toHomeomorph

lemma energyHomeomorph_apply (s : ℝ≥0) : energyHomeomorph s=energyMap s := rfl

lemma energyHomeomorph_zero : (energyHomeomorph 0).val=0 :=
  modelEnergy_at_zero

lemma energyHomeomorph_positive (s : ℝ≥0) (hs : 0<s) :
    0 < (energyHomeomorph s).val := modelEnergy_positive s hs

lemma energyHomeomorph_preimage_prefix (t : ActualOperator.LowEnergy) :
    energyHomeomorph ⁻¹' Iic t=Iic (energyHomeomorph.symm t) := by
  ext s
  exact energyOrderIso.le_symm_apply.symm

end WP.V5.Stage1.PantsEnergy
