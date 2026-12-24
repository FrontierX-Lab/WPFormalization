import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativePatchWeight

/-! Transport the integrals and integrability of the weighted derivative across the atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set
open scoped Topology ContDiff ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville

open ComplexEtale.Pieces.Moving.FibreIntegral

local notation "Δ" => mirror ((1, Complex.I) : ℂ × ℂ)

variable {ι : Type} [Fintype ι] (C : Plane.Cover ι) (P : ι → ℂ → ℂ)

theorem spin_weight_transport (a b : ι)
    (hi : Integrable (spinBorder (C.weight a a) (P a)))
    (he : ∀ᵐ z : ℂ, z ∈ (C.change a b).source →
      P a z = P b (C.change a b z) * deriv (C.change a b) z) :
    Integrable (spinSource C P a b) ∧ Integrable (spinTarget C P b a) ∧
    (∫ z, spinSource C P a b z) = ∫ z, spinTarget C P b a z := by
  let T := C.change a b
  have hl : ∀ z ∉ T.source, spinSource C P a b z = 0 := by
    intro z hz
    by_cases h : z ∈ tsupport (C.weight a a)
    · have hu : z ∉ tsupport (C.weight a b) := fun h' => hz (C.left a b ⟨h,h'⟩)
      have hv : C.weight a b z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hu).self_of_nhds
      simp [spinSource,hv]
    simp [spinSource,spin_border_zero h]
  have hr : ∀ z ∉ T.target, spinTarget C P b a z = 0 := by
    intro z hz
    by_cases h : z ∈ tsupport (C.weight b b)
    · have hu : z ∉ tsupport (C.weight b a) := fun h' => hz (C.right a b ⟨h,h'⟩)
      simp [spinTarget,spin_border_zero hu]
    have hv : C.weight b b z = 0 := (notMem_tsupport_iff_eventuallyEq.mp h).self_of_nhds
    simp [spinTarget,hv]
  have hs : Integrable (spinSource C P a b) := by
    refine (hi.integrableOn.mul_continuousOn (C.smooth a b).continuous.continuousOn
      (C.compact a)).integrable_of_forall_notMem_eq_zero ?_
    intro z hz
    simp [spin_border_zero hz]
  have hd (z) (hz : z ∈ T.source) := ((C.holomorphic a b z hz).restrictScalars ℝ).hasFDerivAt
  have hm := T.open_source.measurableSet
  have hc : spinSource C P a b =ᵐ[volume.restrict T.source]
      fun z => |(fderiv ℝ T z).det| • spinTarget C P b a (T z) := by
    filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae he] with z hz h
    have hh : C.weight a a =ᶠ[𝓝 z] C.weight b a ∘ T := by
      filter_upwards [T.open_source.mem_nhds hz] with w hw using (C.move _ _ w hw).2
    have ht := spin_border_change (C.smooth b a) (C.holomorphic a b z hz) hh (h hz)
    change spinSource C P a b z = |(fderiv ℝ T z).det| • spinTarget C P b a (T z)
    rw [spinSource,spinTarget,ht,(C.move a b z hz).1,smul_eq_mul,mul_assoc]
  refine ⟨hs,?_,?_⟩
  · have ht := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm
      (fun z hz => (hd z hz).hasFDerivWithinAt) T.injOn (g := spinTarget C P b a)
    have him : T '' T.source = T.target := by
      exact Subset.antisymm (image_subset_iff.mpr fun _ h => T.map_source h)
        fun _ h => ⟨_,T.map_target h,T.right_inv h⟩
    rw [him] at ht
    exact (ht.mpr (hs.integrableOn.congr hc)).integrable_of_forall_notMem_eq_zero hr
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hl,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hr,
    integral_target_eq_integral_abs_det_fderiv_smul volume hd]
  exact integral_congr_ae hc

theorem spin_weight_cancel
    (hi : ∀ a, Integrable (spinBorder (C.weight a a) (P a)))
    (he : ∀ a b, ∀ᵐ z : ℂ, z ∈ (C.change a b).source →
      P a z = P b (C.change a b z) * deriv (C.change a b) z) :
    (∑ a, ∫ z, spinBorder (C.weight a a) (P a) z) = 0 := by
  have ht (a b : ι) := spin_weight_transport C P a b (hi a) (he a b)
  calc
    _ = ∑ a, ∑ b, ∫ z, spinSource C P a b z := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← integral_finsetSum _ (fun b _ => (ht a b).1)]
      simp only [(spin_weight_sum C P a _).1]
    _ = ∑ a, ∑ b, ∫ z, spinTarget C P a b z := by
      simp only [fun a b => (ht a b).2.2]
      rw [Finset.sum_comm]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      rw [← integral_finsetSum _ (fun b _ => (ht b a).2.1)]
      simp only [(spin_weight_sum C P a _).2, integral_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville
