import Papers.WP.Proof.Spectral.Hecke.Scalar.WaistProfileBasics
/-! The literal source sInf cutoff is identified with the unique threshold,
not replaced by an arbitrary inverse function. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeScalarProof
open Set Filter Real WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeProfileProof
open scoped Topology

lemma waist_threshold_interval (t:ℝ) (ht:0 < t) (htq:t < 1/4) :
    ∃ s:ℝ,0 < s ∧ waistProfile s=t ∧
      {x:ℝ | 0 ≤ x ∧ waistProfile x ≤ t}=Ici s := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp waistProfile_tendsto_zero).2 t ht)
  let A := max N 1
  have hA : 0 < A := (by norm_num : (0:ℝ) < 1).trans_le (le_max_right _ _)
  have hAT : waistProfile A < t := hN A (le_max_left _ _)
  have hcont : ContinuousOn waistProfile (Icc 0 A) := waistProfile_continuousOn.mono Icc_subset_Ici_self
  have hRange : t∈Icc (waistProfile A) (waistProfile 0) := ⟨hAT.le,by rw [waistProfile_at_zero];exact htq.le⟩
  obtain ⟨s,hs,hEq⟩ := intermediate_value_Icc' hA.le hcont hRange
  have hsp : 0 < s := by
    by_contra! hh
    have hz : s=0 := le_antisymm hh hs.1
    rw [hz,waistProfile_at_zero] at hEq
    linarith
  refine ⟨s,hsp,hEq,?_⟩
  ext x
  constructor
  · intro hx
    change 0 ≤ x ∧ waistProfile x ≤ t at hx
    change s ≤ x
    by_contra! hxs
    have he := waistProfile_strictAntiOn hx.1 hsp.le hxs
    rw [hEq] at he
    linarith [hx.2]
  · intro hx
    change s ≤ x at hx
    change 0 ≤ x ∧ waistProfile x ≤ t
    have hxp : 0 ≤ x := hsp.le.trans hx
    refine ⟨hxp,?_⟩
    have he := waistProfile_strictAntiOn.antitoneOn hsp.le hxp hx
    simpa only [hEq] using he

lemma actual_waist_threshold_exact (a c:ℝ) (ha:0 < a) (hc:0 < c) (ht:a*c^2 < 1/4) :
    0 < edgeWaistCutoff a c ∧ waistProfile (edgeWaistCutoff a c)=a*c^2 := by
  obtain ⟨s,hsp,hEq,hSet⟩ := waist_threshold_interval (a*c^2) (by positivity) ht
  have hCut : edgeWaistCutoff a c=s := by
    unfold edgeWaistCutoff
    change sInf {x:ℝ | 0 ≤ x ∧ waistProfile x ≤ a*c^2}=s
    rw [hSet,csInf_Ici]
  rw [hCut]
  exact ⟨hsp,hEq⟩

end WP.V5.Spectral.HeckeScalarProof
