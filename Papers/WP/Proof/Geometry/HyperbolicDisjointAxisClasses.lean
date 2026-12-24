import Papers.WP.Proof.Geometry.HyperbolicCoincidentPrimitiveClasses

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.FreeLoops

open Axial Axial.Classification PrimitiveAxisBridge
open WP.Geometry.HyperbolicBoundary

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- If straight axes belonging to two disjoint original simple loops meet
up to deck translation, their actual endpoints are conjugate or inverse.
The alternating-endpoint case contradicts actual disjoint traces; the
coincident-axis case retains the necessary same-class alternative. -/
theorem conjugateOrInverse_of_disjoint_straight_axes_meet
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (F H : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (hH : ∀ t, OrbitSurface.projection Γ (H t) = g.map t)
    (γ δ : Γ) (hendγ : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hendδ : H 1 = (δ : SL(2, ℝ)) • H 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (hd : Disjoint f.trace g.trace) (b : Γ) (s t : ℝ)
    (he : hyperbolicAxis γ hγ s = (b : SL(2, ℝ)) • hyperbolicAxis δ hδ t) :
    ∃ c : Γ, δ = c * γ * c⁻¹ ∨ δ = c * γ⁻¹ * c⁻¹ := by
  let P := conjugator γ hγ
  let R := conjugator δ hδ
  let Q : SL(2, ℝ) := P⁻¹ * b * R
  have he' : axis s = Q • axis t := by
    have h := congrArg (fun z : ℍ => P⁻¹ • z) he
    simpa only [hyperbolicAxis, conjugateAxis, P, R, Q, mul_smul, inv_smul_smul] using h
  obtain ⟨v, hv, hvaxis⟩ := exists_verticalParameter t
  have hz : (axisCurve Q v).im = 0 := by
    rw [axisCurve_eq_cayley Q v hv, hvaxis, ← he']
    exact cayley_axis_im_zero s
  rcases alternate_or_diameter_of_axisCurve_im_zero Q v hv hz with halt | hdiam
  · let G := wholeLift Γ F γ hendγ
    let K := wholeLift Γ H δ hendδ
    obtain ⟨x, y, hxy⟩ := periodic_curves_cross γ δ hγ hδ G K
      (wholeLift_add_one Γ F γ hendγ) (wholeLift_add_one Γ H δ hendδ)
      (wholeLift_injective Γ f hf F hF γ hendγ hγ) Q halt
    have hxy' : G x = (b : SL(2, ℝ)) • K y := by
      have h := congrArg (fun z : ℍ => P • z) hxy
      simpa only [normalizedCurve, P, R, Q, mul_smul, smul_inv_smul] using h
    have hproj : OrbitSurface.projection Γ (G x) = OrbitSurface.projection Γ (K y) :=
      (congrArg (OrbitSurface.projection Γ) hxy').trans (OrbitSurface.projection_smul Γ b _)
    have hxf : OrbitSurface.projection Γ (G x) ∈ f.trace := by
      rw [← wholeLift_projected_trace Γ f F hF γ hendγ]
      exact ⟨x, rfl⟩
    have hxg : OrbitSurface.projection Γ (G x) ∈ g.trace := by
      rw [hproj, ← wholeLift_projected_trace Γ g H hH δ hendδ]
      exact ⟨y, rfl⟩
    exact False.elim (Set.disjoint_left.mp hd hxf hxg)
  · exact conjugateOrInverse_of_coincident_axes Γ γ δ hγ hδ
      (primitive_of_simple_hyperbolic_lift Γ f hf F hF γ hendγ hγ)
      (primitive_of_simple_hyperbolic_lift Γ g hg H hH δ hendδ hδ) b hdiam

/-- Exact geometric alternative for the canonical primitive axes of two
actual disjoint simple loop lifts. -/
theorem canonical_classes_equal_or_disjoint
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (F H : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (hH : ∀ t, OrbitSurface.projection Γ (H t) = g.map t)
    (γ δ : Γ) (hendγ : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hendδ : H 1 = (δ : SL(2, ℝ)) • H 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (hpγ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ γ)
    (hpδ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ δ)
    (hd : Disjoint f.trace g.trace) :
    Classes.classOf Γ (primitiveAxis Γ γ hγ hpγ) =
      Classes.classOf Γ (primitiveAxis Γ δ hδ hpδ) ∨
    Disjoint (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ))
      (OrbitSurface.projection Γ '' range (hyperbolicAxis δ hδ)) := by
  classical
  by_cases hdisj : Disjoint (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ))
      (OrbitSurface.projection Γ '' range (hyperbolicAxis δ hδ))
  · exact Or.inr hdisj
  · left
    obtain ⟨z, hzγ, hzδ⟩ := Set.not_disjoint_iff.mp hdisj
    obtain ⟨x, ⟨s, rfl⟩, hx⟩ := hzγ
    obtain ⟨y, ⟨t, rfl⟩, hy⟩ := hzδ
    have heq : OrbitSurface.projection Γ (hyperbolicAxis δ hδ t) =
        OrbitSurface.projection Γ (hyperbolicAxis γ hγ s) := hy.trans hx.symm
    obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp heq
    obtain ⟨c, hc | hc⟩ := conjugateOrInverse_of_disjoint_straight_axes_meet Γ f g hf hg
      F H hF hH γ δ hendγ hendδ hγ hδ hd b s t hb.symm
    · apply (Classes.class_eq_iff Γ _ _).mpr
      refine ⟨deckEquiv Γ c, Or.inl ?_⟩
      change deckEquiv Γ δ = deckEquiv Γ c * deckEquiv Γ γ * (deckEquiv Γ c)⁻¹
      rw [hc, map_mul, map_mul, map_inv]
    · apply (Classes.class_eq_iff Γ _ _).mpr
      refine ⟨deckEquiv Γ c, Or.inr ?_⟩
      change deckEquiv Γ δ = deckEquiv Γ c * (deckEquiv Γ γ)⁻¹ * (deckEquiv Γ c)⁻¹
      rw [hc, map_mul, map_mul, map_inv, map_inv]

end WP.Geometry.HyperbolicModel.FreeLoops
