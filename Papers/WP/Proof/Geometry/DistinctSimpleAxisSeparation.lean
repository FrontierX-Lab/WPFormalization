import Papers.WP.Proof.Geometry.PowerAxisRange

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Metric
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel Axial Classification

theorem not_zpow_of_disjoint_hyperbolic_axes (Γ : Subgroup SL(2, ℝ))
    (γ δ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (hd : Disjoint (range (hyperbolicAxis γ hγ)) (range (hyperbolicAxis δ hδ))) :
    ¬ ∃ n : ℤ, γ = δ ^ n := by
  rintro ⟨n, hn⟩
  have he := range_hyperbolicAxis_eq_of_zpow γ δ hγ hδ n (congrArg Subtype.val hn)
  have hz : hyperbolicAxis γ hγ 0 ∈ range (hyperbolicAxis δ hδ) := by
    rw [← he]
    exact mem_range_self 0
  exact Set.disjoint_left.mp hd (mem_range_self 0) hz

/-- The three noncrossing conditions needed for the sharp quantitative
collar estimate follow from two original simple loops and disjoint
projected axis traces. They are not extra geometric hypotheses. -/
theorem simple_lifts_axis_separation (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (F G : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (hG : ∀ t, OrbitSurface.projection Γ (G t) = g.map t)
    (γ δ : Γ) (hendF : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hendG : G 1 = (δ : SL(2, ℝ)) • G 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (hd : Disjoint (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ))
      (OrbitSurface.projection Γ '' range (hyperbolicAxis δ hδ)))
    (s t : ℝ) :
    Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)) +
        Real.arsinh (1 / Real.sinh (translationLength (δ : SL(2, ℝ)) / 2)) ≤
      dist (hyperbolicAxis γ hγ s) (hyperbolicAxis δ hδ t) := by
  have h₀ : Disjoint (range (hyperbolicAxis γ hγ)) (range (hyperbolicAxis δ hδ)) := by
    rw [Set.disjoint_left]
    intro z hzγ hzδ
    exact Set.disjoint_left.mp hd (mem_image_of_mem _ hzγ) (mem_image_of_mem _ hzδ)
  have hpγ := FreeLoops.primitive_of_simple_hyperbolic_lift Γ f hf F hF γ hendF hγ
  have hpδ := FreeLoops.primitive_of_simple_hyperbolic_lift Γ g hg G hG δ hendG hδ
  have hiγ := FreeLoops.simple_axis_intersection_deck_power Γ f hf F hF γ hendF hγ hpγ
  have hiδ := FreeLoops.simple_axis_intersection_deck_power Γ g hg G hG δ hendG hδ hpδ
  have h₁ := axis_translation_disjoint_of_intersection_power Γ δ hδ hiδ γ
    (not_zpow_of_disjoint_hyperbolic_axes Γ γ δ hγ hδ h₀)
  have h₂ := axis_translation_disjoint_of_intersection_power Γ γ hγ hiγ δ
    (not_zpow_of_disjoint_hyperbolic_axes Γ δ γ hδ hγ h₀.symm)
  exact actual_hyperbolic_axes_separation Γ γ δ hγ hδ h₀ h₁ h₂ s t

end WP.Geometry.HyperbolicCollar
