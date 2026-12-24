import Papers.WP.Proof.Geometry.ActualSimpleCollarEmbedding

noncomputable section
open scoped MatrixGroups UpperHalfPlane ENNReal
open Set Metric MeasureTheory Topology
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel Axial Classification CyclicCoordinates

/-- The original Simple and PositiveHomotopyLength hypotheses themselves
produce an actual lifted axis with its standard ambient collar area and
the actual cyclic collar's open embedding. No primitive or hyperbolic
property, lifted endpoint, or collar separation is an extra input. -/
theorem exists_standard_collar_of_simple_positive (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hp : f.PositiveHomotopyLength) :
    ∃ (F : C(unitInterval, ℍ)) (γ : Γ)
      (_hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
      (_hend : F 1 = (γ : SL(2, ℝ)) • F 0)
      (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|),
      OrbitSurface.area Γ
        {p | infDist p (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) <
          Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))} =
        ENNReal.ofReal (2 * translationLength (γ : SL(2, ℝ)) /
          Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)) ∧
      (let := cyclic_discreteTopology γ hγ
       let := cyclic_isCancelSMul γ hγ
       IsOpenEmbedding (fun p : cyclicTube γ hγ
         (Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))) =>
           cyclicInclusion Γ γ p.val)) := by
  obtain ⟨F, γ, hF, hend, hγ⟩ := FreeLoops.exists_hyperbolic_deck_lift_of_positiveHomotopyLength Γ f hp
  refine ⟨F, γ, congrFun hF, hend, hγ, ?_, ?_⟩
  · exact area_simple_lift_standard_collar Γ f hf F (congrFun hF) γ hend hγ
  · exact simple_lift_cyclic_collar_isOpenEmbedding Γ f hf F (congrFun hF) γ hend hγ

end WP.Geometry.HyperbolicCollar
