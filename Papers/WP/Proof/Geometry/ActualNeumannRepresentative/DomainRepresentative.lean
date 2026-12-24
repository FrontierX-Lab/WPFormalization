import Papers.WP.Proof.Geometry.ActualNeumannRepresentative.AreaNullTransport

/-! The original actual weak formula and its energy depend only on the L²
representative. All null sets are transported through the SAME quotient area,
not through a selected lift assumed to preserve null sets. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

theorem weakGradientOn_congr_ae {Omega : Set Plane} {f f' gx gy : Plane → ℂ}
    (hf : WeakGradientOn Omega f gx gy) (heq : f =ᵐ[volume.restrict Omega] f') :
    WeakGradientOn Omega f' gx gy := by
  obtain ⟨hlocal, hx, hy, htest⟩ := hf
  refine ⟨hlocal.congr heq, hx, hy, ?_⟩
  intro phi hphi hcompact hsupport
  obtain ⟨hx, hy⟩ := htest phi hphi hcompact hsupport
  constructor
  · rw [← hx]
    apply integral_congr_ae
    filter_upwards [heq] with p hp
    rw [hp]
  · rw [← hy]
    apply integral_congr_ae
    filter_upwards [heq] with p hp
    rw [hp]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (hI : (interior C).Nonempty)

theorem actual_domain_projection_ae (hInv : Invariant Γ C) (hc : IsClosed C)
    {P : Space Γ C → Prop} (h : ∀ᵐ x ∂canonicalArea Γ C, P x) :
    ∀ᵐ z : ℍ ∂volume, z ∈ C → P (projection Γ C (basePoint C hI) z) := by
  have hbad : canonicalArea Γ C {x | ¬P x} = 0 := (ae_iff.mp h)
  have hamb : OrbitSurface.area Γ (Subtype.val '' {x | ¬P x}) = 0 := by
    rwa [canonicalArea_apply Γ C hInv hc] at hbad
  have hnot := orbit_projection_ae Γ (measure_eq_zero_iff_ae_notMem.mp hamb)
  filter_upwards [hnot] with z hz
  intro hzC
  by_contra hn
  exact hz ⟨projection Γ C (basePoint C hI) z, hn,
    projection_val_of_mem Γ C (basePoint C hI) z hzC⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem domainPlaneLift_coords (u : Space Γ C → ℂ) (z : ℍ) :
    domainPlaneLift Γ C hI u (z.re, z.im) =
      u (projection Γ C (basePoint C hI) z) := by
  have heta : (⟨⟨z.re, z.im⟩, z.im_pos⟩ : ℍ) = z := by
    apply UpperHalfPlane.ext
    exact Complex.eta _
  simp only [domainPlaneLift, dite_eq_left z.im_pos, heta]

theorem domainPlaneLift_congr_ae (hInv : Invariant Γ C) (hc : IsClosed C)
    {u u' : Space Γ C → ℂ} (heq : u =ᵐ[canonicalArea Γ C] u') :
    domainPlaneLift Γ C hI u =ᵐ[volume.restrict (planeInterior C)]
      domainPlaneLift Γ C hI u' := by
  have hup : ∀ᵐ z : ℍ ∂volume, (z.re, z.im) ∈ planeInterior C →
      domainPlaneLift Γ C hI u (z.re, z.im) =
        domainPlaneLift Γ C hI u' (z.re, z.im) := by
    filter_upwards [actual_domain_projection_ae Γ C hI hInv hc
      (P := fun x => u x = u' x) heq] with z hz
    intro hp
    exact (domainPlaneLift_coords Γ C hI u z).trans
      ((hz (interior_subset hp.2)).trans (domainPlaneLift_coords Γ C hI u' z).symm)
  exact plane_restrict_ae_of_upperHalfPlane_ae
    (planeInterior_isOpen C).measurableSet (fun _ hp => hp.1)
    (P := fun p => domainPlaneLift Γ C hI u p = domainPlaneLift Γ C hI u' p) hup

theorem domainWeakEnergy_congr_ae (hInv : Invariant Γ C) (hc : IsClosed C)
    {u u' : Space Γ C → ℂ} (heq : u =ᵐ[canonicalArea Γ C] u') :
    domainWeakEnergy Γ C hI u = domainWeakEnergy Γ C hI u' := by
  have hp := domainPlaneLift_congr_ae Γ C hI hInv hc heq
  apply le_antisymm
  · refine le_iInf fun gx => le_iInf fun gy => le_iInf fun h' => ?_
    exact iInf_le_of_le gx (iInf_le_of_le gy
      (iInf_le_of_le (weakGradientOn_congr_ae h' hp.symm) le_rfl))
  · refine le_iInf fun gx => le_iInf fun gy => le_iInf fun h => ?_
    exact iInf_le_of_le gx (iInf_le_of_le gy
      (iInf_le_of_le (weakGradientOn_congr_ae h hp) le_rfl))

/-- The original L²-representative infimum is removed by a proved a.e. identity. -/
theorem neumannFormEnergy_eq_domainWeakEnergy (hInv : Invariant Γ C) (hc : IsClosed C)
    (u : Space Γ C → ℂ) (hu : MemLp u 2 (canonicalArea Γ C)) :
    neumannFormEnergy Γ C hI (hu.toLp u) = domainWeakEnergy Γ C hI u := by
  apply le_antisymm
  · exact iInf_le_of_le u (iInf_le_of_le hu (iInf_le_of_le rfl le_rfl))
  · refine le_iInf fun u' => le_iInf fun hu' => le_iInf fun heq => ?_
    have heq' : u' =ᵐ[canonicalArea Γ C] u := (hu'.toLp_eq_toLp_iff hu).mp heq
    exact le_of_eq (domainWeakEnergy_congr_ae Γ C hI hInv hc heq').symm

end WP.V5.Stage1.FermiCollar
