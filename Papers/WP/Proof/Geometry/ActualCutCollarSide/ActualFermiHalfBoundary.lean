import Papers.WP.Proof.Geometry.ActualCutCollarSide.ActualFermiHalfCutDomain
import Papers.WP.Proof.Geometry.ActualFiniteCutPeriodicBoundary

/-! The positive physical half supplies a genuine child boundary axis and
its ORIGINAL generator in the actual child subgroup. This is produced from
the original cut complement; boundary membership is not a caller field. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial Axial.Classification

theorem actualPrimitiveFermiChart_axis_zero (Gamma : Subgroup SL(2, ℝ))
    [IsCancelSMul Gamma ℍ] (c : Classes.Primitive Gamma) (t : ℝ) :
    (actualPrimitiveFermiChart Gamma c ((Classes.representative Gamma c).axis t)).1 = 0 := by
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  have hdeck : u.deck = deckEquiv Gamma gamma :=
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm
  have hgamma := representedAxis_hyperbolic Gamma u gamma hdeck
  have hm : u.axis t ∈ range (hyperbolicAxis gamma hgamma) := by
    rw [← representedAxis_range_eq Gamma u gamma hgamma hdeck]
    exact mem_range_self t
  have hzero := infDist_zero_of_mem hm
  rw [actual_upstairs_distance_Fermi] at hzero
  exact abs_eq_zero.mp hzero

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (c : Classes.Primitive Gamma) (hc : c ∈ F) (R : ℝ) (hR : 0 < R)
    (hwidth : R ≤ Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2)))

include hs hd hc hR hwidth

theorem actual_positive_Fermi_axis_frontier :
    range (Classes.representative Gamma c).axis ⊆
      frontier (pieceDomain Gamma F ((actualPrimitiveFermiChart Gamma c).symm (R / 2, 0))) := by
  let e := actualPrimitiveFermiChart Gamma c
  let z := e.symm (R / 2, 0)
  obtain ⟨hz, hhalf⟩ := actual_positive_Fermi_half_cut_domain Gamma F hs hd c hc R hR hwidth
  rintro x ⟨t, rfl⟩
  have hzero := actualPrimitiveFermiChart_axis_zero Gamma c t
  have hinside : (Classes.representative Gamma c).axis t ∈ pieceDomain Gamma F z := by
    apply hhalf
    refine ⟨e ((Classes.representative Gamma c).axis t), ?_, e.symm_apply_apply _⟩
    have hzero' : (e ((Classes.representative Gamma c).axis t)).1 = 0 := hzero
    exact ⟨by rw [hzero']; exact ⟨le_rfl, hR.le⟩, mem_univ _⟩
  refine ⟨subset_closure hinside, ?_⟩
  intro hI
  rw [pieceDomain_interior_eq_component Gamma F z hz] at hI
  have hnot := cutComponent_subset Gamma F z hI
  exact hnot ⟨c, hc, ⟨_, mem_range_self t, rfl⟩⟩

theorem actual_positive_Fermi_one_lift_frontier :
    axisLift Gamma c 1 ⊆
      frontier (pieceDomain Gamma F ((actualPrimitiveFermiChart Gamma c).symm (R / 2, 0))) := by
  simpa only [axisLift, one_smul, Set.image_id'] using
    actual_positive_Fermi_axis_frontier Gamma F hs hd c hc R hR hwidth

theorem actual_positive_Fermi_generator_mem_pieceGroup :
    (((deckEquiv Gamma).symm (Classes.representative Gamma c).deck : Gamma) : SL(2, ℝ)) ∈
      pieceGroup Gamma F ((actualPrimitiveFermiChart Gamma c).symm (R / 2, 0)) := by
  obtain ⟨hz, _⟩ := actual_positive_Fermi_half_cut_domain Gamma F hs hd c hc R hR hwidth
  have h := cutLiftGenerator_mem_pieceGroup Gamma F hs hd _ hz c hc 1
    (actual_positive_Fermi_one_lift_frontier Gamma F hs hd c hc R hR hwidth)
  simpa only [cutLiftGenerator, one_mul, inv_one, mul_one] using h

end WP.V5.Stage1.FermiCollar
