import Papers.WP.Proof.Geometry.ActualTrimmedWeakEnergy.InteriorPieceEnergy
import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.ActualNativeBoundaryEnergyBudget
import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.WeakPhysicalEnergyL2
import Papers.WP.Proof.Geometry.ActualPeriodicWeakGradients.OriginalGradientH1Trace
import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.ActualNativeBoundaryWeakL2

/-! Original finite Neumann energy now supplies genuine H1 traces on the
same actual inward chart, without a smooth representative or assumed
periodic raw derivative. Both original sides of the trace are retained. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_child_domain_H1_traces (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (c : Classes.Primitive Gamma) (hc : c ∈ F)
    (delta : Gamma) (hfrontier : axisLift Gamma c delta ⊆ frontier (pieceDomain Gamma F z))
    (C : Set ℍ) (hInv : Invariant (pieceGroup Gamma F z) C) (hC : IsClosed C)
    (hI : (interior C).Nonempty)
    (lo hi : ℝ) (hlt : lo < hi)
    (hinside : (actualCutLiftFermiChart Gamma c delta).symm ''
      (Ioo lo hi ×ˢ (univ : Set ℝ)) ⊆ interior C)
    (hwidth : ∀ r ∈ Icc lo hi, |r| < Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2)))
    (u : Space (pieceGroup Gamma F z) C → ℂ)
    (hu : MemLp u 2 (canonicalArea (pieceGroup Gamma F z) C))
    (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C)
      (domainPlaneLift (pieceGroup Gamma F z) C hI u) gx gy)
    (hE : domainGradientEnergy (pieceGroup Gamma F z) C gx gy < ⊤) :
    let A := actualCutLiftFrame Gamma c delta
    let ell := Classes.length Gamma c
    let w := (domainPlaneLift (pieceGroup Gamma F z) C hI u ∘ moebiusPlane A) ∘ fermiPlane ell
    let Gx := framedFermiWeakGradientX A ell gx gy
    let Gy := framedFermiWeakGradientY A ell gx gy
    ∃ qL qR : ℝ → ℂ,
      hasCylinderH1Traces lo hi w (cylinderWeakPeriodization Gx)
        (cylinderWeakPeriodization Gy) qL qR ∧
      cylinderWeakPeriodization Gx =ᵐ[volume.restrict (openCylinder lo hi)] Gx ∧
      cylinderWeakPeriodization Gy =ᵐ[volume.restrict (openCylinder lo hi)] Gy ∧
      (∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell Gx Gy p)
        ∂modeCellMeasure lo hi) ≤
        domainGradientEnergy (pieceGroup Gamma F z) C gx gy := by
  let A := actualCutLiftFrame Gamma c delta
  let ell := Classes.length Gamma c
  let w := (domainPlaneLift (pieceGroup Gamma F z) C hI u ∘ moebiusPlane A) ∘ fermiPlane ell
  let Gx := framedFermiWeakGradientX A ell gx gy
  let Gy := framedFermiWeakGradientY A ell gx gy
  have hell : 0 < ell := Classes.length_pos Gamma c
  have hframe (p : Plane) : (actualCutLiftFermiChart Gamma c delta).symm p =
      A • fermiPoint p.1 (ell * p.2) := actualCutLiftFermiChart_symm_frame Gamma c delta p
  have hwe : WeakGradientOn (openCylinder lo hi) w Gx Gy := by
    apply actual_domain_fermi_weak_pullback _ _ _ A ell lo hi hell.ne' ?_ u gx gy hw
    intro p hp
    rw [← hframe]
    exact hinside ⟨p, ⟨hp, mem_univ _⟩, rfl⟩
  have hperiod : cylinderPeriodic w := by
    let eta : pieceGroup Gamma F z := ⟨cutLiftGenerator Gamma c delta,
      cutLiftGenerator_mem_pieceGroup Gamma F hs hd z hz c hc delta hfrontier⟩
    intro r theta
    change ((domainPlaneLift (pieceGroup Gamma F z) C hI u ∘ moebiusPlane A) ∘
      fermiPlane ell) (r, theta + 1) =
      ((domainPlaneLift (pieceGroup Gamma F z) C hI u ∘ moebiusPlane A) ∘
        fermiPlane ell) (r, theta)
    rw [actual_domain_Fermi_pullback_value, actual_domain_Fermi_pullback_value,
      ← actualCutLiftFermiChart_symm_frame, ← actualCutLiftFermiChart_symm_frame,
      actualCutLiftFermiChart_symm_add_one Gamma c delta (r, theta)]
    exact congrArg u (actual_domain_projection_smul (pieceGroup Gamma F z) C hInv _ eta _)
  let e := actualCutLiftFermiChart Gamma c delta
  let S := e.symm '' (Icc lo hi ×ˢ Ico (0 : ℝ) 1)
  have hS : MeasurableSet S := e.symm.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Icc.prod measurableSet_Ico)
  have hclosure : e.symm '' (Icc lo hi ×ˢ (univ : Set ℝ)) =
      closure (e.symm '' (Ioo lo hi ×ˢ (univ : Set ℝ))) := by
    rw [← e.symm.image_closure, closure_prod_eq, closure_Ioo hlt.ne, closure_univ]
  have hsub : S ⊆ C := by
    apply (image_mono (prod_mono Subset.rfl (subset_univ _))).trans
    rw [hclosure]
    exact closure_minimal (hinside.trans interior_subset) hC
  have hinj := actual_child_lift_closed_cell_projection_inj Gamma F z c delta
    (hs c hc) lo hi hwidth
  have hmp := actual_domain_projection_injective_piece (pieceGroup Gamma F z) C hInv hC
    (basePoint C hI) hS hsub hinj
  have he := (actualCutLiftFermiChart_symm_measurePreserving Gamma c delta).restrict_preimage hS
  rw [preimage_image_eq _ e.symm.injective] at he
  have hmass := (hu.mono_measure Measure.restrict_le_self).comp_measurePreserving (hmp.comp he)
  have hmass' : MemLp w 2 ((physicalFermiArea ell).restrict
      (Icc lo hi ×ˢ Ico (0 : ℝ) 1)) := by
    convert hmass using 1
    funext p
    exact (actual_domain_Fermi_pullback_value _ _ _ u A ell p).trans
      (congrArg (fun Z : ℍ => u (projection (pieceGroup Gamma F z) C (basePoint C hI) Z))
          (hframe p).symm)
  have hL2 := physicalFermiArea_memLp_closed_cell ell lo hi hell hmass'
  have hbudget : (∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell Gx Gy p)
      ∂modeCellMeasure lo hi) ≤ domainGradientEnergy (pieceGroup Gamma F z) C gx gy := by
    rw [← actual_lift_open_cell_weak_energy_eq]
    apply actual_interior_injective_piece_energy_le (pieceGroup Gamma F z) C hInv hI u gx gy hw
    · exact e.symm.measurableEmbedding.measurableSet_image.mpr
        (measurableSet_Ioo.prod measurableSet_Ico)
    · exact (image_mono (prod_mono Subset.rfl (subset_univ _))).trans hinside
    · exact hinj.mono (image_mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
  have hfinite : (∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell Gx Gy p)
      ∂modeCellMeasure lo hi) < ⊤ := lt_of_le_of_lt hbudget hE
  obtain ⟨hx, hy⟩ := weak_physical_energy_finite_derivative_memLp ell lo hi hell
    w Gx Gy hwe hfinite
  obtain ⟨hwP, hpx, hpy, hax, hay, hxP, hyP⟩ :=
    periodic_weak_H1_representatives lo hi w Gx Gy hwe hperiod hx hy
  obtain ⟨qL, qR, ht⟩ := ApprovedClassical.cylinder_h1_density lo hi hlt w
    (cylinderWeakPeriodization Gx) (cylinderWeakPeriodization Gy) hwP
    hperiod hpx hpy hL2 hxP hyP
  exact ⟨qL, qR, ht, hax, hay, hbudget⟩

end WP.V5.Stage1.FermiCollar
