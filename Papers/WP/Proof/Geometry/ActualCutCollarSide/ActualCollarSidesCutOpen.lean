import Papers.WP.Proof.Geometry.ActualCutCollarSide.ActualSimpleCollarAxisAvoidance
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualTrimmedPrimitiveCollars
import Papers.WP.Proof.Geometry.ActualFiniteCutComponents

/-! Nonzero radial points of either standard collar half lie in the true
upstairs complement of the ENTIRE original multicurve, not only its one axis. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial Axial.Classification
open WP.Geometry.HyperbolicCollar FreeLoops

theorem actual_class_collar_side_mem_cutOpen (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (c : Classes.Primitive Gamma) (hc : c ∈ F) (p : ClassicalTargets.Plane)
    (hwidth : |p.1| < Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2)))
    (hzero : p.1 ≠ 0) :
    let u := Classes.representative Gamma c
    let gamma := (deckEquiv Gamma).symm u.deck
    let hgamma := representedAxis_hyperbolic Gamma u gamma
      ((deckEquiv Gamma).apply_symm_apply u.deck).symm
    (axialFermiChart gamma hgamma).symm p ∈ cutOpen Gamma F := by
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  have hdeck : u.deck = deckEquiv Gamma gamma :=
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm
  have hgamma := representedAxis_hyperbolic Gamma u gamma hdeck
  have hper := representedAxis_period_eq Gamma u gamma hdeck
  have htrace := representedAxis_projected_trace_eq Gamma u gamma hgamma hdeck
  let z := (axialFermiChart gamma hgamma).symm p
  have hzchart : axialFermiChart gamma hgamma z = p :=
    (axialFermiChart gamma hgamma).apply_symm_apply p
  have hsimple := primitiveLoop_simple_of_period_inj Gamma u (hs c hc)
  have hW : |(axialFermiChart gamma hgamma z).1| <
      Real.arsinh (1 / Real.sinh (translationLength gamma / 2)) := by
    rw [hzchart, ← hper]
    exact hwidth
  have hnot := actual_simple_collar_not_axis Gamma (primitiveLoop Gamma u) hsimple
    (primitiveLift Gamma u) (fun _ => rfl) gamma (primitiveLift_endpoints Gamma u) hgamma z hW
    (by simpa only [hzchart] using hzero)
  have hown : OrbitSurface.projection Gamma z ∈
      {x | infDist x (Classes.trace Gamma c) <
        Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2))} := by
    change infDist _ (OrbitSurface.projection Gamma '' range u.axis) <
      Real.arsinh (1 / Real.sinh (u.period / 2))
    rw [htrace, hper]
    change OrbitSurface.projection Gamma z ∈
      {x | infDist x (OrbitSurface.projection Gamma '' range (hyperbolicAxis gamma hgamma)) <
        Real.arsinh (1 / Real.sinh (translationLength gamma / 2))}
    rw [← projection_image_metric_tube Gamma _ (range_nonempty _)]
    refine ⟨z, ?_, rfl⟩
    change infDist z (range (hyperbolicAxis gamma hgamma)) < _
    rwa [actual_upstairs_distance_Fermi]
  change OrbitSurface.projection Gamma z ∉ cutTrace Gamma F
  rintro ⟨d, hdF, hpd⟩
  by_cases hdc : d = c
  · subst d
    apply hnot
    rw [← htrace]
    exact hpd
  · have hdisj := primitiveAxis_standard_collars_disjoint Gamma u
      (Classes.representative Gamma d) hsimple
      (primitiveLoop_simple_of_period_inj Gamma _ (hs d hdF)) (hd c hc d hdF (Ne.symm hdc))
    have hdinside : OrbitSurface.projection Gamma z ∈
        {x | infDist x (Classes.trace Gamma d) <
          Real.arsinh (1 / Real.sinh (Classes.length Gamma d / 2))} := by
      change infDist _ _ < _
      rw [infDist_zero_of_mem hpd]
      exact Real.arsinh_pos_iff.mpr (one_div_pos.mpr
        (Real.sinh_pos_iff.mpr (by linarith [Classes.length_pos Gamma d])))
    exact Set.disjoint_left.mp hdisj hown hdinside

end WP.V5.Stage1.FermiCollar
