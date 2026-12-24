import Papers.WP.Proof.Geometry.ActualCallerCutHalf.ActualCallerInwardHalf

/-! Deck-translated original boundary lifts retain the physical Fermi chart.
Cut invariance supplies the entire half-strip; the actual caller frontier
then decides the inward side, without a new geometric prior. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

def actualCutLiftFermiChart (Gamma : Subgroup SL(2, ℝ)) [IsCancelSMul Gamma ℍ]
    (c : Classes.Primitive Gamma) (delta : Gamma) : ℍ ≃ₜ Plane :=
  (Homeomorph.smul (delta : SL(2, ℝ))⁻¹).trans (actualPrimitiveFermiChart Gamma c)

theorem actualCutLiftFermiChart_apply (Gamma : Subgroup SL(2, ℝ)) [IsCancelSMul Gamma ℍ]
    (c : Classes.Primitive Gamma) (delta : Gamma) (x : ℍ) :
    actualCutLiftFermiChart Gamma c delta x =
      actualPrimitiveFermiChart Gamma c ((delta : SL(2, ℝ))⁻¹ • x) := rfl

theorem actualCutLiftFermiChart_symm (Gamma : Subgroup SL(2, ℝ)) [IsCancelSMul Gamma ℍ]
    (c : Classes.Primitive Gamma) (delta : Gamma) (p : Plane) :
    (actualCutLiftFermiChart Gamma c delta).symm p =
      (delta : SL(2, ℝ)) • (actualPrimitiveFermiChart Gamma c).symm p := by
  change ((delta : SL(2, ℝ))⁻¹)⁻¹ • (actualPrimitiveFermiChart Gamma c).symm p =
    (delta : SL(2, ℝ)) • (actualPrimitiveFermiChart Gamma c).symm p
  rw [inv_inv]

theorem actualCutLiftFermiChart_zero_iff (Gamma : Subgroup SL(2, ℝ))
    [IsCancelSMul Gamma ℍ] (c : Classes.Primitive Gamma) (delta : Gamma) (x : ℍ) :
    (actualCutLiftFermiChart Gamma c delta x).1 = 0 ↔ x ∈ axisLift Gamma c delta := by
  rw [actualCutLiftFermiChart_apply, actualPrimitiveFermiChart_zero_iff_axis]
  constructor
  · intro hx
    exact ⟨(delta : SL(2, ℝ))⁻¹ • x, hx, smul_inv_smul _ _⟩
  · rintro ⟨y, hy, rfl⟩
    change (delta : SL(2, ℝ))⁻¹ • ((delta : SL(2, ℝ)) • y) ∈
      range (Classes.representative Gamma c).axis
    simpa only [inv_smul_smul] using hy

theorem actualCutLiftFermiChart_axis_zero (Gamma : Subgroup SL(2, ℝ))
    [IsCancelSMul Gamma ℍ] (c : Classes.Primitive Gamma) (delta : Gamma) (t : ℝ) :
    (actualCutLiftFermiChart Gamma c delta
      ((delta : SL(2, ℝ)) • (Classes.representative Gamma c).axis t)).1 = 0 := by
  rw [actualCutLiftFermiChart_apply, inv_smul_smul]
  exact actualPrimitiveFermiChart_axis_zero Gamma c t

theorem actual_lift_boundary_inward_half (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (c : Classes.Primitive Gamma) (hc : c ∈ F) (delta : Gamma) (z : ℍ)
    (hfrontier : axisLift Gamma c delta ⊆ frontier (pieceDomain Gamma F z))
    (R : ℝ) (hR : 0 < R)
    (hwidth : R ≤ Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2))) :
    let e := actualCutLiftFermiChart Gamma c delta
    (e.symm (R / 2, 0) ∈ cutComponent Gamma F z ∧
      e.symm '' (Icc 0 R ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z) ∨
    (e.symm (-R / 2, 0) ∈ cutComponent Gamma F z ∧
      e.symm '' (Icc (-R) 0 ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z) := by
  apply actual_Fermi_frontier_inward_half Gamma F z (actualCutLiftFermiChart Gamma c delta) R hR
  · intro p hp hp0
    rw [actualCutLiftFermiChart_symm]
    exact (cutOpen_invariant Gamma F delta _).mpr
      (actual_class_collar_side_mem_cutOpen Gamma F hs hd c hc p (hp.trans_le hwidth) hp0)
  · intro y hy
    refine ⟨c, hc, ?_⟩
    rw [← projection_axisLift Gamma c delta]
    exact mem_image_of_mem _ ((actualCutLiftFermiChart_zero_iff Gamma c delta y).mp hy)
  · exact hfrontier ⟨_, mem_range_self 0, rfl⟩
  · exact actualCutLiftFermiChart_axis_zero Gamma c delta 0

end WP.V5.Stage1.FermiCollar
