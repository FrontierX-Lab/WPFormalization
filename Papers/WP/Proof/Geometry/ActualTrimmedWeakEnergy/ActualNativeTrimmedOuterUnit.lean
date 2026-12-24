import Papers.WP.Proof.Geometry.ActualTrimmedWeakEnergy.ActualOuterAnnulusTrimmedInterior
import Papers.WP.Proof.Geometry.ActualCallerCutHalf.ActualNativeBoundaryInwardHalf

/-! Every actual native boundary of the original caller internally receives
an outer unit strip inside the SAME genuinely trimmed child-domain. No
side-selection, whole-family avoidance or nonempty-interior field is added. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F)
    (k : ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z)))
    (b : ℝ) (hb : ∀ c ∈ F, Classes.length Gamma c < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹)

include hs hd hz hb hsmall k

theorem actual_native_boundary_trimmed_outer_unit :
    let i := boundaryComponentLift Gamma F hs hd z hz k
    let e := actualCutLiftFermiChart Gamma i.val.1.val i.val.2
    let R := physicalTrimmingRadius (finiteCutBoundaryPeriod Gamma F hs hd z hz k) b
    (e.symm '' (Ioo R (R + 1) ×ˢ (univ : Set ℝ)) ⊆
      interior (actualTrimmedPieceDomain Gamma F z b)) ∨
    (e.symm '' (Ioo (-(R + 1)) (-R) ×ˢ (univ : Set ℝ)) ⊆
      interior (actualTrimmedPieceDomain Gamma F z b)) := by
  let i := boundaryComponentLift Gamma F hs hd z hz k
  let e := actualCutLiftFermiChart Gamma i.val.1.val i.val.2
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz k
  let R := physicalTrimmingRadius ell b
  have hell : 0 < ell := finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k
  have hb' : ell < b := hb i.val.1.val i.val.1.property
  have hR : 0 < R := physicalTrimmingRadius_pos ell b hell hb'
  have hwide := physical_trimming_outer_unit_lt_standard ell b hell hb' hsmall
  have htrim (p : ClassicalTargets.Plane) (hp : |p.1| < R + 1)
      (hpr : R < |p.1|) :
      OrbitSurface.projection Gamma (e.symm p) ∈
        interior (actualTrimmedAmbient Gamma F b) := by
    rw [actualCutLiftFermiChart_symm]
    change OrbitSurface.projection Gamma
      (i.val.2 • (actualPrimitiveFermiChart Gamma i.val.1.val).symm p) ∈ _
    rw [OrbitSurface.projection_smul]
    apply actual_class_outer_annulus_trimmed_interior Gamma F hs hd b hb hsmall
      i.val.1.val i.val.1.property
    · rw [(actualPrimitiveFermiChart Gamma i.val.1.val).apply_symm_apply]
      exact hp.trans hwide
    · rw [(actualPrimitiveFermiChart Gamma i.val.1.val).apply_symm_apply]
      exact hpr
  obtain hpos | hneg := actual_native_trimmed_half_and_outer_unit
    Gamma F hs hd z hz k b hb' hsmall
  · left
    rintro x ⟨p, hp, rfl⟩
    apply mem_actualTrimmedPieceDomain_interior Gamma F z b
    · rw [pieceDomain_interior_eq_component Gamma F z hz]
      exact hpos.1 ⟨p, ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩, rfl⟩
    · apply htrim p
      · rw [abs_of_pos (by linarith [hp.1.1])]
        exact hp.1.2
      · rw [abs_of_pos (by linarith [hp.1.1])]
        exact hp.1.1
  · right
    rintro x ⟨p, hp, rfl⟩
    apply mem_actualTrimmedPieceDomain_interior Gamma F z b
    · rw [pieceDomain_interior_eq_component Gamma F z hz]
      exact hneg.1 ⟨p, ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩, rfl⟩
    · apply htrim p
      · rw [abs_of_neg (by linarith [hp.1.2])]
        linarith [hp.1.1]
      · rw [abs_of_neg (by linarith [hp.1.2])]
        linarith [hp.1.2]

theorem actual_native_boundary_trimmed_interior_nonempty :
    (interior (actualTrimmedPieceDomain Gamma F z b)).Nonempty := by
  let i := boundaryComponentLift Gamma F hs hd z hz k
  let e := actualCutLiftFermiChart Gamma i.val.1.val i.val.2
  let R := physicalTrimmingRadius (finiteCutBoundaryPeriod Gamma F hs hd z hz k) b
  obtain hp | hn := actual_native_boundary_trimmed_outer_unit Gamma F hs hd z hz k b hb hsmall
  · exact ⟨e.symm (R + 1 / 2, 0), hp ⟨(R + 1 / 2, 0),
      ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, rfl⟩⟩
  · exact ⟨e.symm (-R - 1 / 2, 0), hn ⟨(-R - 1 / 2, 0),
      ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, rfl⟩⟩

end WP.V5.Stage1.FermiCollar
