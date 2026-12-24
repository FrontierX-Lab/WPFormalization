import Papers.WP.Proof.Geometry.ActualCallerWeakLift.ActualGlobalWeakTrial
import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.ActualCallerCellWeakEnergy

/-! A genuine global caller weak gradient has EXACTLY the original physical
trial energy on a true injective period cell. Equality is obtained from weak
uniqueness on the actual open cylinder and actual chart change of variables. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_caller_open_band_mem_interior (Gamma : Subgroup SL(2, ℝ))
    [IsCancelSMul Gamma ℍ] (F : Finset (Classes.Primitive Gamma)) (z : ℍ)
    (c : Classes.Primitive Gamma) (delta : Gamma) (lo hi : ℝ)
    (hfull : (actualCutLiftFermiChart Gamma c delta).symm ''
      (Icc lo hi ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z)
    (p : Plane) (hp : p ∈ openCylinder lo hi) :
    (actualCutLiftFermiChart Gamma c delta).symm p ∈ interior (pieceDomain Gamma F z) := by
  let e := actualCutLiftFermiChart Gamma c delta
  have hsub : e.symm '' openCylinder lo hi ⊆ pieceDomain Gamma F z := by
    rintro _ ⟨q, hq, rfl⟩
    exact hfull ⟨q, ⟨⟨hq.1.le, hq.2.le⟩, mem_univ _⟩, rfl⟩
  have hopen : IsOpen (e.symm '' openCylinder lo hi) :=
    e.symm.isOpenMap _ ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const))
  exact interior_maximal hsub hopen ⟨p, hp, rfl⟩

theorem actual_caller_trial_cell_energy_eq (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (hz : z ∈ cutOpen Gamma F)
    (c : Classes.Primitive Gamma) (delta : Gamma)
    (base : pieceDomain Gamma F z) (lo hi : ℝ)
    (hfull : (actualCutLiftFermiChart Gamma c delta).symm ''
      (Icc lo hi ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z)
    (U : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ)
    (Gx Gy v dx dy : Plane → ℂ)
    (hglobal : WeakGradientOn (planeInterior (pieceDomain Gamma F z))
      (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
        (pieceDomain_interior_nonempty Gamma F z hz) U) Gx Gy)
    (hlocal : WeakGradientOn (openCylinder lo hi) v dx dy)
    (hvalue : ∀ p : Plane, p.1 ∈ Icc lo hi →
      U (projection (pieceGroup Gamma F z) (pieceDomain Gamma F z) base
        ((actualCutLiftFermiChart Gamma c delta).symm p)) = v p) :
    actualWeakPieceEnergy ((actualCutLiftFermiChart Gamma c delta).symm ''
      (Ioo lo hi ×ˢ Ico (0 : ℝ) 1)) Gx Gy =
      ∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity (Classes.length Gamma c) dx dy p)
        ∂modeCellMeasure lo hi := by
  let K := pieceGroup Gamma F z
  let C := pieceDomain Gamma F z
  let hI := pieceDomain_interior_nonempty Gamma F z hz
  let ell := Classes.length Gamma c
  let A := actualCutLiftFrame Gamma c delta
  let e := actualCutLiftFermiChart Gamma c delta
  let f := ((domainPlaneLift K C hI U ∘ moebiusPlane A) ∘ fermiPlane ell)
  have hchart (p : Plane) (hp : p ∈ openCylinder lo hi) :
      A • fermiPoint p.1 (ell * p.2) ∈ interior C := by
    rw [← actualCutLiftFermiChart_symm_frame Gamma c delta p]
    exact actual_caller_open_band_mem_interior Gamma F z c delta lo hi hfull p hp
  have hpull := actual_domain_fermi_weak_pullback K C hI A ell lo hi
    (Classes.length_pos Gamma c).ne' hchart U Gx Gy hglobal
  have hfv : EqOn f v (openCylinder lo hi) := by
    intro p hp
    change ((domainPlaneLift K C hI U ∘ moebiusPlane A) ∘ fermiPlane ell) p = v p
    rw [actual_domain_Fermi_pullback_value]
    have he : A • fermiPoint p.1 (ell * p.2) = e.symm p :=
      (actualCutLiftFermiChart_symm_frame Gamma c delta p).symm
    rw [he]
    have hmem := hfull ⟨p, ⟨⟨hp.1.le, hp.2.le⟩, mem_univ _⟩, rfl⟩
    have hproj : projection K C (basePoint C hI) (e.symm p) = projection K C base (e.symm p) := by
      apply Subtype.ext
      rw [projection_val_of_mem _ _ _ _ hmem, projection_val_of_mem _ _ _ _ hmem]
    rw [hproj]
    exact hvalue p ⟨hp.1.le, hp.2.le⟩
  have hopen : IsOpen (openCylinder lo hi) := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)
  have hweak := weakGradientOn_congr_function hopen.measurableSet hfv hpull
  obtain ⟨hx, hy⟩ := weakGradientOn_unique hopen hweak hlocal
  have hsub : Ioo lo hi ×ˢ Icc (0 : ℝ) 1 ⊆ openCylinder lo hi := fun _ hp => hp.1
  have hx' := ae_restrict_of_ae_restrict_of_subset hsub hx
  have hy' := ae_restrict_of_ae_restrict_of_subset hsub hy
  rw [actual_lift_open_cell_weak_energy_eq Gamma c delta lo hi Gx Gy]
  apply lintegral_congr_ae
  filter_upwards [hx', hy'] with p hpx hpy
  rw [cylinderWeakPhysicalDensity, hpx, hpy]
  rfl

end WP.V5.Stage1.FermiCollar
