import Papers.WP.Proof.Geometry.ActualCutCollarSide.ActualFermiHalfBoundary

/-! The opposite physical half has its own genuine cut component. Its
boundary axis and original generator are produced in that actual subgroup;
no identification of opposite components is postulated. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (c : Classes.Primitive Gamma) (hc : c ∈ F) (R : ℝ) (hR : 0 < R)
    (hwidth : R ≤ Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2)))

include hs hd hc hR hwidth

theorem actual_negative_Fermi_axis_frontier :
    range (Classes.representative Gamma c).axis ⊆
      frontier (pieceDomain Gamma F ((actualPrimitiveFermiChart Gamma c).symm (-R / 2, 0))) := by
  let e := actualPrimitiveFermiChart Gamma c
  let z := e.symm (-R / 2, 0)
  obtain ⟨hz, hhalf⟩ := actual_negative_Fermi_half_cut_domain Gamma F hs hd c hc R hR hwidth
  rintro x ⟨t, rfl⟩
  have hzero : (e ((Classes.representative Gamma c).axis t)).1 = 0 :=
    actualPrimitiveFermiChart_axis_zero Gamma c t
  have hinside : (Classes.representative Gamma c).axis t ∈ pieceDomain Gamma F z := by
    apply hhalf
    refine ⟨e ((Classes.representative Gamma c).axis t), ?_, e.symm_apply_apply _⟩
    exact ⟨by rw [hzero]; exact ⟨by linarith, le_rfl⟩, mem_univ _⟩
  refine ⟨subset_closure hinside, ?_⟩
  intro hI
  rw [pieceDomain_interior_eq_component Gamma F z hz] at hI
  have hnot := cutComponent_subset Gamma F z hI
  exact hnot ⟨c, hc, ⟨_, mem_range_self t, rfl⟩⟩

theorem actual_negative_Fermi_one_lift_frontier :
    axisLift Gamma c 1 ⊆
      frontier (pieceDomain Gamma F ((actualPrimitiveFermiChart Gamma c).symm (-R / 2, 0))) := by
  simpa only [axisLift, one_smul, Set.image_id'] using
    actual_negative_Fermi_axis_frontier Gamma F hs hd c hc R hR hwidth

theorem actual_negative_Fermi_generator_mem_pieceGroup :
    (((deckEquiv Gamma).symm (Classes.representative Gamma c).deck : Gamma) : SL(2, ℝ)) ∈
      pieceGroup Gamma F ((actualPrimitiveFermiChart Gamma c).symm (-R / 2, 0)) := by
  obtain ⟨hz, _⟩ := actual_negative_Fermi_half_cut_domain Gamma F hs hd c hc R hR hwidth
  have h := cutLiftGenerator_mem_pieceGroup Gamma F hs hd _ hz c hc 1
    (actual_negative_Fermi_one_lift_frontier Gamma F hs hd c hc R hR hwidth)
  simpa only [cutLiftGenerator, one_mul, inv_one, mul_one] using h

end WP.V5.Stage1.FermiCollar
