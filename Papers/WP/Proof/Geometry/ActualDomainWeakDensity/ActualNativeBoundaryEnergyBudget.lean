import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.ActualDomainPieceEnergy
import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.ActualCallerCellWeakEnergy

/-! Every original physical boundary has an internally selected inward
period cell whose entire weak energy is bounded by the original child
fundamental-domain energy, with coefficient one. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_caller_cylinder_energy_le (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (c : Classes.Primitive Gamma) (hc : c ∈ F)
    (delta : Gamma) (lo hi : ℝ)
    (hinside : (actualCutLiftFermiChart Gamma c delta).symm ''
      (Ioo lo hi ×ˢ (univ : Set ℝ)) ⊆ cutComponent Gamma F z)
    (hwidth : ∀ r ∈ Icc lo hi, |r| < Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2)))
    (u : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior (pieceDomain Gamma F z))
      (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
        (pieceDomain_interior_nonempty Gamma F z hz) u) gx gy) :
    (∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity (Classes.length Gamma c)
      (framedFermiWeakGradientX (actualCutLiftFrame Gamma c delta) (Classes.length Gamma c) gx gy)
      (framedFermiWeakGradientY (actualCutLiftFrame Gamma c delta)
        (Classes.length Gamma c) gx gy) p)
        ∂modeCellMeasure lo hi) ≤
      domainGradientEnergy (pieceGroup Gamma F z) (pieceDomain Gamma F z) gx gy := by
  let e := actualCutLiftFermiChart Gamma c delta
  let S := e.symm '' (Ioo lo hi ×ˢ Ico (0 : ℝ) 1)
  have hS : MeasurableSet S := e.symm.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Ioo.prod measurableSet_Ico)
  have hsub : S ⊆ pieceDomain Gamma F z := by
    intro x hx
    apply subset_closure
    exact hinside ((image_mono (prod_mono Subset.rfl (subset_univ _))) hx)
  have hinj := (actual_child_lift_closed_cell_projection_inj Gamma F z c delta
    (hs c hc) lo hi hwidth).mono
      (image_mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
  rw [← actual_lift_open_cell_weak_energy_eq]
  exact actual_domain_injective_piece_energy_le (pieceGroup Gamma F z) (pieceDomain Gamma F z)
    (pieceDomain_invariant Gamma F z) (pieceDomain_closed Gamma F z)
    (pieceDomain_interior_nonempty Gamma F z hz)
    (pieceDomain_locallyGeodesicBoundary Gamma F hs hd z hz) u gx gy hw S hS hsub hinj

theorem actual_native_boundary_original_energy_budget (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F)
    (k : ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z)))
    (b : ℝ) (hb : finiteCutBoundaryPeriod Gamma F hs hd z hz k < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (u : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior (pieceDomain Gamma F z))
      (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
        (pieceDomain_interior_nonempty Gamma F z hz) u) gx gy) :
    let i := boundaryComponentLift Gamma F hs hd z hz k
    let e := actualCutLiftFermiChart Gamma i.val.1.val i.val.2
    let A := actualCutLiftFrame Gamma i.val.1.val i.val.2
    let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz k
    let R := physicalTrimmingRadius ell b
    let E := domainGradientEnergy (pieceGroup Gamma F z) (pieceDomain Gamma F z) gx gy
    let Gx := framedFermiWeakGradientX A ell gx gy
    let Gy := framedFermiWeakGradientY A ell gx gy
    (e.symm '' (Ioo 0 (R + 1) ×ˢ (univ : Set ℝ)) ⊆ cutComponent Gamma F z ∧
      (∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell Gx Gy p)
        ∂modeCellMeasure 0 (R + 1)) ≤ E) ∨
    (e.symm '' (Ioo (-(R + 1)) 0 ×ˢ (univ : Set ℝ)) ⊆ cutComponent Gamma F z ∧
      (∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell Gx Gy p)
        ∂modeCellMeasure (-(R + 1)) 0) ≤ E) := by
  let i := boundaryComponentLift Gamma F hs hd z hz k
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz k
  let R := physicalTrimmingRadius ell b
  have hell := finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k
  have hwide : R + 1 < Real.arsinh (1 / Real.sinh (ell / 2)) :=
    physical_trimming_outer_unit_lt_standard ell b hell hb hsmall
  obtain hpos | hneg := actual_native_trimmed_half_and_outer_unit
    Gamma F hs hd z hz k b hb hsmall
  · left
    refine ⟨hpos.1, actual_caller_cylinder_energy_le Gamma F hs hd z hz
      i.val.1.val i.val.1.property i.val.2 0 (R + 1) hpos.1 ?_ u gx gy hw⟩
    intro r hr
    rw [abs_of_nonneg hr.1]
    exact hr.2.trans_lt hwide
  · right
    refine ⟨hneg.1, actual_caller_cylinder_energy_le Gamma F hs hd z hz
      i.val.1.val i.val.1.property i.val.2 (-(R + 1)) 0 hneg.1 ?_ u gx gy hw⟩
    intro r hr
    rw [abs_of_nonpos hr.2]
    exact (by linarith [hr.1] : -r ≤ R + 1).trans_lt hwide

end WP.V5.Stage1.FermiCollar
