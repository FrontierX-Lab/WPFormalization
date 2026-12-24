import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.ActualCallerCellL2
import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.PhysicalAreaCellL2

/-! The original Neumann representative has genuine cylinder weak
derivatives AND cell L2 on the same internally selected native inward side.
All boundary periods, labels, frames and original function are unchanged. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_caller_closed_band_of_open (Gamma : Subgroup SL(2, ℝ))
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (e : ℍ ≃ₜ Plane)
    (lo hi : ℝ) (hlt : lo < hi)
    (hsub : e.symm '' (Ioo lo hi ×ˢ (univ : Set ℝ)) ⊆ cutComponent Gamma F z) :
    e.symm '' (Icc lo hi ×ˢ Ico (0 : ℝ) 1) ⊆ pieceDomain Gamma F z := by
  have hclosed : e.symm '' (Icc lo hi ×ˢ (univ : Set ℝ)) =
      closure (e.symm '' (Ioo lo hi ×ˢ (univ : Set ℝ))) := by
    rw [← e.symm.image_closure, closure_prod_eq, closure_Ioo hlt.ne, closure_univ]
  have hm : e.symm '' (Icc lo hi ×ˢ Ico (0 : ℝ) 1) ⊆
      e.symm '' (Icc lo hi ×ˢ (univ : Set ℝ)) :=
    image_mono (prod_mono Subset.rfl (subset_univ _))
  rw [hclosed] at hm
  exact hm.trans (closure_mono hsub)

theorem actual_native_boundary_original_weak_L2 (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F)
    (k : ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z)))
    (b : ℝ) (hb : finiteCutBoundaryPeriod Gamma F hs hd z hz k < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (u : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ)
    (hu : MemLp u 2 (canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)))
    (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior (pieceDomain Gamma F z))
      (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
        (pieceDomain_interior_nonempty Gamma F z hz) u) gx gy) :
    let i := boundaryComponentLift Gamma F hs hd z hz k
    let A := actualCutLiftFrame Gamma i.val.1.val i.val.2
    let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz k
    let R := physicalTrimmingRadius ell b
    let w := (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
      (pieceDomain_interior_nonempty Gamma F z hz) u ∘ moebiusPlane A) ∘ fermiPlane ell
    let Gx := framedFermiWeakGradientX A ell gx gy
    let Gy := framedFermiWeakGradientY A ell gx gy
    cylinderPeriodic w ∧
      ((WeakGradientOn (openCylinder 0 (R + 1)) w Gx Gy ∧
        MemLp w 2 (modeCellMeasure 0 (R + 1))) ∨
       (WeakGradientOn (openCylinder (-(R + 1)) 0) w Gx Gy ∧
        MemLp w 2 (modeCellMeasure (-(R + 1)) 0))) := by
  let i := boundaryComponentLift Gamma F hs hd z hz k
  let A := actualCutLiftFrame Gamma i.val.1.val i.val.2
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz k
  let R := physicalTrimmingRadius ell b
  let w := (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
    (pieceDomain_interior_nonempty Gamma F z hz) u ∘ moebiusPlane A) ∘ fermiPlane ell
  have hell : 0 < ell := finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k
  have hR : 0 < R := physicalTrimmingRadius_pos ell b hell hb
  have hwide : R + 1 < Real.arsinh (1 / Real.sinh (ell / 2)) :=
    physical_trimming_outer_unit_lt_standard ell b hell hb hsmall
  have hframe (p : Plane) : (actualCutLiftFermiChart Gamma i.val.1.val i.val.2).symm p =
      A • fermiPoint p.1 (ell * p.2) :=
    actualCutLiftFermiChart_symm_frame Gamma i.val.1.val i.val.2 p
  have hlocal (lo hi : ℝ) (hlt : lo < hi)
      (hinside : (actualCutLiftFermiChart Gamma i.val.1.val i.val.2).symm ''
        (Ioo lo hi ×ˢ (univ : Set ℝ)) ⊆ cutComponent Gamma F z)
      (hwidth : ∀ r ∈ Icc lo hi, |r| < Real.arsinh (1 / Real.sinh (ell / 2))) :
      WeakGradientOn (openCylinder lo hi) w
        (framedFermiWeakGradientX A ell gx gy) (framedFermiWeakGradientY A ell gx gy) ∧
          MemLp w 2 (modeCellMeasure lo hi) := by
    constructor
    · apply actual_domain_fermi_weak_pullback _ _ _ A ell lo hi hell.ne' ?_ u gx gy hw
      intro p hp
      rw [← hframe, pieceDomain_interior_eq_component Gamma F z hz]
      exact hinside ⟨p, ⟨hp, mem_univ _⟩, rfl⟩
    · have hsub := actual_caller_closed_band_of_open Gamma F z
        (actualCutLiftFermiChart Gamma i.val.1.val i.val.2) lo hi hlt hinside
      have hm := actual_caller_closed_cell_memLp Gamma F z i.val.1.val i.val.2
        (hs _ i.val.1.property) lo hi hwidth hsub
          (basePoint (pieceDomain Gamma F z) (pieceDomain_interior_nonempty Gamma F z hz)) u hu
      apply physicalFermiArea_memLp_closed_cell ell lo hi hell
      convert hm using 1
      · funext p
        exact (actual_domain_Fermi_pullback_value _ _ _ u A ell p).trans
          (congrArg (fun Z : ℍ => u (projection (pieceGroup Gamma F z) (pieceDomain Gamma F z)
            (basePoint (pieceDomain Gamma F z) (pieceDomain_interior_nonempty Gamma F z hz)) Z))
              (hframe p).symm)
      · rfl
  refine ⟨actual_caller_domain_Fermi_periodic Gamma F hs hd z hz i.val.1.val
    i.val.1.property i.val.2 i.property u, ?_⟩
  obtain hpos | hneg := actual_native_trimmed_half_and_outer_unit
    Gamma F hs hd z hz k b hb hsmall
  · left
    apply hlocal 0 (R + 1) (by linarith) hpos.1
    intro r hr
    rw [abs_of_nonneg hr.1]
    exact hr.2.trans_lt hwide
  · right
    apply hlocal (-(R + 1)) 0 (by linarith) hneg.1
    intro r hr
    rw [abs_of_nonpos hr.2]
    exact (by linarith [hr.1] : -r ≤ R + 1).trans_lt hwide

end WP.V5.Stage1.FermiCollar
