import Papers.WP.Proof.Geometry.ActualCallerCutHalf.ActualLiftedCallerHalf
import Papers.WP.Proof.Geometry.ActualFiniteCutBoundaryCircleSum

/-! EVERY original physical boundary component of the caller's SAME closed
cut surface receives its inward physical half. All original cusp/half-side
labels and boundary periods remain those of the existing canonical producer. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

theorem actual_native_boundary_inward_half (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F)
    (k : ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z)))
    (R : ℝ) (hR : 0 < R)
    (hwidth : R ≤ Real.arsinh (1 / Real.sinh (finiteCutBoundaryPeriod Gamma F hs hd z hz k / 2))) :
    let i := boundaryComponentLift Gamma F hs hd z hz k
    let e := actualCutLiftFermiChart Gamma i.val.1.val i.val.2
    (e.symm (R / 2, 0) ∈ cutComponent Gamma F z ∧
      e.symm '' (Icc 0 R ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z) ∨
    (e.symm (-R / 2, 0) ∈ cutComponent Gamma F z ∧
      e.symm '' (Icc (-R) 0 ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z) := by
  let i := boundaryComponentLift Gamma F hs hd z hz k
  exact actual_lift_boundary_inward_half Gamma F hs hd i.val.1.val i.val.1.property
    i.val.2 z i.property R hR hwidth

theorem actual_native_trimmed_half_and_outer_unit (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F)
    (k : ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z)))
    (b : ℝ) (hb : finiteCutBoundaryPeriod Gamma F hs hd z hz k < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    let i := boundaryComponentLift Gamma F hs hd z hz k
    let e := actualCutLiftFermiChart Gamma i.val.1.val i.val.2
    let R := physicalTrimmingRadius (finiteCutBoundaryPeriod Gamma F hs hd z hz k) b
    (e.symm '' (Ioo 0 (R + 1) ×ˢ (univ : Set ℝ)) ⊆ cutComponent Gamma F z ∧
      e.symm '' (Icc 0 R ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z) ∨
    (e.symm '' (Ioo (-(R + 1)) 0 ×ˢ (univ : Set ℝ)) ⊆ cutComponent Gamma F z ∧
      e.symm '' (Icc (-R) 0 ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z) := by
  let i := boundaryComponentLift Gamma F hs hd z hz k
  let e := actualCutLiftFermiChart Gamma i.val.1.val i.val.2
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz k
  let R := physicalTrimmingRadius ell b
  have hell := finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k
  have hR := physicalTrimmingRadius_pos ell b hell hb
  have hwide := physical_trimming_outer_unit_lt_standard ell b hell hb hsmall
  have hchoice := actual_native_boundary_inward_half Gamma F hs hd z hz k (R + 1)
    (by linarith) hwide.le
  have hpoint (p : ClassicalTargets.Plane) (hp : |p.1| < R + 1) (hp0 : p.1 ≠ 0) :
      e.symm p ∈ cutOpen Gamma F := by
    rw [actualCutLiftFermiChart_symm]
    apply (cutOpen_invariant Gamma F i.val.2 _).mpr
    exact actual_class_collar_side_mem_cutOpen Gamma F hs hd i.val.1.val i.val.1.property p
      (hp.trans_le hwide.le) hp0
  rcases hchoice with ⟨_hm, hhalf⟩ | ⟨_hm, hhalf⟩
  · left
    constructor
    · rintro x ⟨p, hp, rfl⟩
      rw [← pieceDomain_inter_cutOpen Gamma F z hz]
      refine ⟨hhalf ⟨p, ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩, rfl⟩, hpoint p ?_ hp.1.1.ne'⟩
      rw [abs_of_pos hp.1.1]
      exact hp.1.2
    · exact (image_mono (prod_mono (Icc_subset_Icc le_rfl (by linarith))
        (Subset.refl _))).trans hhalf
  · right
    constructor
    · rintro x ⟨p, hp, rfl⟩
      rw [← pieceDomain_inter_cutOpen Gamma F z hz]
      refine ⟨hhalf ⟨p, ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩, rfl⟩, hpoint p ?_ hp.1.2.ne⟩
      rw [abs_of_neg hp.1.2]
      linarith [hp.1.1]
    · exact (image_mono (prod_mono (Icc_subset_Icc (by linarith) le_rfl)
        (Subset.refl _))).trans hhalf

end WP.V5.Stage1.FermiCollar
