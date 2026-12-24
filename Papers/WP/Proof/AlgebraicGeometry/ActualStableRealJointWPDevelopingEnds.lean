import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingPrimitive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingTail
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingPeriod

/-! Analytic germs at the original markings imply short displacements for every end. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped MatrixGroups UpperHalfPlane Topology ENNReal ContDiff Manifold
open Filter MeasureTheory Set
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Filling.Developing
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open Axial Axial.Classification Axial.AxisClassification
variable {Γ Δ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
   [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk

theorem high_analytic (F : ℍ → ℍ) (c : ParabolicCuspClass Γ)
    {U : Set (FilledPoint Γ)} (hU : U ∈ 𝓝 (newPoint Γ c))
    (h : ∀ z : ℍ, oldPoint Γ (OrbitSurface.projection Γ z) ∈ U →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ F z) :
    ∃ Y : ℝ, ∀ w : ℍ, Y < w.im → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞
      (fun z : ℍ => F (cuspClassFrame Γ c • z)) w := by
  obtain ⟨d, hd, hu⟩ := centre_tail c hU
  let P := cuspClassFrame Γ c
  let q := cuspClassShift Γ c
  let a := (cuspClassPrimitive Γ c).val
  refine ⟨|q| / (2 * Real.sinh d), fun w hw => ?_⟩
  have hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℍ => P • z) :=
    UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ P) (by simp)
  refine (h (P • w) (hu _ ?_)).comp w (hp w)
  rw [cuspClassRegionAt_representative]
  refine ⟨P • w, ?_, rfl⟩
  rw [displacementRegion_horoball P a q d hd (cuspClassFrame_form Γ c)]
  exact ⟨w, hw, rfl⟩

theorem analytic_contracts (F : ℍ ≃ₜ ℍ)
    (h : ∀ c : ParabolicCuspClass Γ, ∃ U ∈ 𝓝 (newPoint Γ c),
      ∀ z : ℍ, oldPoint Γ (OrbitSurface.projection Γ z) ∈ U →
        ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ F z) : ContractsEnds F Γ := by
  intro c ε he
  obtain ⟨U, hU, H⟩ := h c
  obtain ⟨Y, hy⟩ := high_analytic F c hU H
  let P := cuspClassFrame Γ c
  let q := cuspClassShift Γ c
  let a := (cuspClassPrimitive Γ c).val
  obtain ⟨M, hm⟩ := shrinking_period _ Y hy q ε he
  let L := |M| + 1
  have hl : 0 < L := by unfold L; positivity
  have hq : 0 < |q| := abs_pos.mpr (cuspClassShift_ne_zero Γ c)
  let d := Real.arsinh (|q| / (2 * L))
  have hd : 0 < d := Real.arsinh_pos_iff.mpr (by positivity)
  refine ⟨d, hd, fun z hz => ?_⟩
  change z ∈ displacementRegion (a : SL(2, ℝ)) d at hz
  rw [displacementRegion_horoball P a q d hd (cuspClassFrame_form Γ c)] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  change |q| / (2 * Real.sinh d) < w.im at hw
  have heq : |q| / (2 * Real.sinh d) = L := by
    rw [show Real.sinh d = _ from Real.sinh_arsinh _]
    field_simp
  rw [heq] at hw
  have ha : a • (P • w) = P • (q +ᵥ w) := by
    change (a : SL(2, ℝ)) • (P • w) = _
    simpa using framed_parabolic_zpow P a q (cuspClassFrame_form Γ c) (1 : ℤ) w
  change dist (F (P • w)) (F (a • (P • w))) < _
  rw [ha]
  exact hm w ((lt_of_le_of_lt (le_abs_self _) (lt_add_one _)).trans hw)

end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
