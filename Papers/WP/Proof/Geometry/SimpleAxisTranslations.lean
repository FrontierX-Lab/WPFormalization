import Papers.WP.Proof.Geometry.AxialPowerNormalizer
import Papers.WP.Proof.Geometry.HyperbolicSimpleAxisIntersection
import Papers.WP.Proof.Geometry.HyperbolicSimplePrimitive

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial Classification

theorem axis_translation_disjoint_of_intersection_power
    (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hi : ∀ (c : Γ) (s t : ℝ), hyperbolicAxis γ hγ s =
      (c : SL(2, ℝ)) • hyperbolicAxis γ hγ t → ∃ n : ℤ, c = γ ^ n)
    (b : Γ) (hb : ¬ ∃ n : ℤ, b = γ ^ n) :
    Disjoint (range (hyperbolicAxis γ hγ))
      (range (fun t => (b : SL(2, ℝ)) • hyperbolicAxis γ hγ t)) := by
  rw [Set.disjoint_left]
  rintro z ⟨s, hs⟩ ⟨t, ht⟩
  exact hb (hi b s t (hs.trans ht.symm))

theorem axis_three_disjoint_of_intersection_power
    (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hi : ∀ (c : Γ) (s t : ℝ), hyperbolicAxis γ hγ s =
      (c : SL(2, ℝ)) • hyperbolicAxis γ hγ t → ∃ n : ℤ, c = γ ^ n)
    (b : Γ) (hb : ¬ ∃ n : ℤ, b = γ ^ n) :
    Disjoint (range (hyperbolicAxis γ hγ))
        (range (fun t => (b : SL(2, ℝ)) • hyperbolicAxis γ hγ t)) ∧
      Disjoint (range (fun t => (b : SL(2, ℝ)) • hyperbolicAxis γ hγ t))
        (range (fun t => (γ : SL(2, ℝ)) • ((b : SL(2, ℝ)) • hyperbolicAxis γ hγ t))) ∧
      Disjoint (range (hyperbolicAxis γ hγ))
        (range (fun t => ((b * γ * b⁻¹ : Γ) : SL(2, ℝ)) • hyperbolicAxis γ hγ t)) := by
  refine ⟨axis_translation_disjoint_of_intersection_power Γ γ hγ hi b hb, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro z ⟨s, hs⟩ ⟨t, ht⟩
    have he : hyperbolicAxis γ hγ s =
        ((b⁻¹ * γ * b : Γ) : SL(2, ℝ)) • hyperbolicAxis γ hγ t := by
      have h := congrArg (fun z : ℍ => (b : SL(2, ℝ))⁻¹ • z) (hs.trans ht.symm)
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul] using h
    obtain ⟨n, hn⟩ := hi (b⁻¹ * γ * b) s t he
    have hconj : (b : SL(2, ℝ))⁻¹ * (γ : SL(2, ℝ)) * b = (γ : SL(2, ℝ)) ^ n :=
      congrArg Subtype.val hn
    obtain ⟨u, v, huv⟩ := axis_intersection_of_conjugate_power γ b hγ n hconj
    exact hb (hi b u v huv)
  · rw [Set.disjoint_left]
    rintro z ⟨s, hs⟩ ⟨t, ht⟩
    obtain ⟨n, hn⟩ := hi (b * γ * b⁻¹) s t (hs.trans ht.symm)
    have hconj : (b : SL(2, ℝ)) * (γ : SL(2, ℝ)) * (b : SL(2, ℝ))⁻¹ =
        (γ : SL(2, ℝ)) ^ n := congrArg Subtype.val hn
    obtain ⟨u, v, huv⟩ := axis_intersection_of_conjugate_power γ (b : SL(2, ℝ))⁻¹ hγ n
      (by simpa only [inv_inv] using hconj)
    have he : hyperbolicAxis γ hγ v = (b : SL(2, ℝ)) • hyperbolicAxis γ hγ u := by
      have h := congrArg (fun z : ℍ => (b : SL(2, ℝ)) • z) huv
      simpa only [smul_inv_smul] using h.symm
    exact hb (hi b v u he)

/-- The three geometric hypotheses of the sharp collar argument are now
proved from the original Simple condition. Primitivity of the lifted deck
endpoint is derived by the existing actual simple-loop theorem. -/
theorem simple_axis_three_disjoint (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (HyperbolicModel.OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ))
    (hF : ∀ t, HyperbolicModel.OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hend : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (b : Γ) (hb : ¬ ∃ n : ℤ, b = γ ^ n) :
    Disjoint (range (hyperbolicAxis γ hγ))
        (range (fun t => (b : SL(2, ℝ)) • hyperbolicAxis γ hγ t)) ∧
      Disjoint (range (fun t => (b : SL(2, ℝ)) • hyperbolicAxis γ hγ t))
        (range (fun t => (γ : SL(2, ℝ)) • ((b : SL(2, ℝ)) • hyperbolicAxis γ hγ t))) ∧
      Disjoint (range (hyperbolicAxis γ hγ))
        (range (fun t => ((b * γ * b⁻¹ : Γ) : SL(2, ℝ)) • hyperbolicAxis γ hγ t)) := by
  have hp := HyperbolicModel.FreeLoops.primitive_of_simple_hyperbolic_lift Γ f hf F hF γ hend hγ
  exact axis_three_disjoint_of_intersection_power Γ γ hγ
    (HyperbolicModel.FreeLoops.simple_axis_intersection_deck_power Γ f hf F hF γ hend hγ hp)
    b hb

end WP.Geometry.HyperbolicCollar
