import Papers.WP.Proof.Geometry.HyperbolicSimpleAxisIntersection
import Papers.WP.Proof.Geometry.HyperbolicSimpleRepresentative

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.FreeLoops

open Axial Axial.Classification Axial.PrimitiveRoots PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual arclength-parametrized geodesic of a simple loop is injective
on one half-open primitive period. The period is the actual translation
length, and the primitive endpoint is proved from the original simple loop. -/
theorem simple_hyperbolicAxis_injOn
    (f : ClosedLoop (OrbitSurface Γ)) (hsimple : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hγend : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    Set.InjOn (OrbitSurface.projection Γ ∘ hyperbolicAxis γ hγ)
      (Ico 0 (translationLength (γ : SL(2, ℝ)))) := by
  have hp := primitive_of_simple_hyperbolic_lift Γ f hsimple F hF γ hγend hγ
  intro s hs t ht he
  obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he
  change (b : SL(2, ℝ)) • hyperbolicAxis γ hγ s = hyperbolicAxis γ hγ t at hb
  obtain ⟨n, hn⟩ := simple_axis_intersection_deck_power Γ f hsimple F hF γ hγend hγ hp
    b t s hb.symm
  have hbe : hyperbolicAxis γ hγ t =
      (γ : SL(2, ℝ)) ^ n • hyperbolicAxis γ hγ s := by
    simpa only [hn, Subgroup.coe_zpow] using hb.symm
  rw [zpow_smul_axis _ _ _ (hyperbolicAxis_translates γ hγ)] at hbe
  have hparam := (isometry_hyperbolicAxis γ hγ).injective hbe
  have hL := translationLength_pos γ hγ
  have hnlt : (n : ℝ) < 1 := by
    apply (mul_lt_mul_iff_left₀ hL).mp
    nlinarith only [hparam, hs.1, ht.2]
  have hngt : (-1 : ℝ) < (n : ℝ) := by
    apply (mul_lt_mul_iff_left₀ hL).mp
    nlinarith only [hparam, hs.2, ht.1]
  have hn0 : n = 0 := by
    have hnlt' : n < 1 := by exact_mod_cast hnlt
    have hngt' : -1 < n := by exact_mod_cast hngt
    omega
  simpa only [hn0, Int.cast_zero, zero_mul, add_zero] using hparam.symm

/-- The same axis traversal, normalized to the original unit-interval loop,
is simple in the literal original ClosedLoop sense. -/
theorem primitiveLoop_simple_of_simple_lift
    (f : ClosedLoop (OrbitSurface Γ)) (hsimple : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hγend : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hp : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ) :
    (primitiveLoop Γ (primitiveAxis Γ γ hγ hp)).Simple := by
  intro s hs t ht he
  have hL := translationLength_pos γ hγ
  have hs' : (s : ℝ) * translationLength (γ : SL(2, ℝ)) ∈
      Ico 0 (translationLength (γ : SL(2, ℝ))) :=
    ⟨mul_nonneg hs.1 hL.le, by simpa only [one_mul] using mul_lt_mul_of_pos_right (show (s : ℝ) < 1 from hs.2) hL⟩
  have ht' : (t : ℝ) * translationLength (γ : SL(2, ℝ)) ∈
      Ico 0 (translationLength (γ : SL(2, ℝ))) :=
    ⟨mul_nonneg ht.1 hL.le, by simpa only [one_mul] using mul_lt_mul_of_pos_right (show (t : ℝ) < 1 from ht.2) hL⟩
  have he' := simple_hyperbolicAxis_injOn Γ f hsimple F hF γ hγend hγ hs' ht' he
  exact Subtype.ext (mul_right_cancel₀ hL.ne' he')

/-- Every original simple loop of positive homotopy length has a genuine
simple primitive geodesic representative on the same actual quotient
surface. There is no added hyperbolic or primitive endpoint assumption. -/
theorem exists_simple_primitive_geodesic_of_simple_positive
    (f : ClosedLoop (OrbitSurface Γ)) (hsimple : f.Simple)
    (hpositive : f.PositiveHomotopyLength) :
    ∃ u : PrimitiveAxis (DeckGroup Γ) univ,
      (primitiveLoop Γ u).FreelyHomotopic f ∧
      (primitiveLoop Γ u).Simple ∧
      Set.InjOn (OrbitSurface.projection Γ ∘ u.axis) (Ico 0 u.period) ∧
      (primitiveLoop Γ u).length = ENNReal.ofReal u.period ∧
      ∀ g : ClosedLoop (OrbitSurface Γ), (primitiveLoop Γ u).UnorientedFreelyHomotopic g →
        ENNReal.ofReal u.period ≤ g.length := by
  obtain ⟨F, γ, hF, hγend, hγ⟩ :=
    exists_hyperbolic_deck_lift_of_positiveHomotopyLength Γ f hpositive
  have hp := primitive_of_simple_hyperbolic_lift Γ f hsimple F (congrFun hF) γ hγend hγ
  let u := primitiveAxis Γ γ hγ hp
  refine ⟨u, ?_, ?_, ?_, primitiveLoop_length Γ u, primitiveLoop_length_minimal Γ u⟩
  · obtain ⟨H⟩ := freelyHomotopic_primitiveLoop_of_lift Γ f F hF γ hγend hγ hp
    exact ⟨H.symm⟩
  · exact primitiveLoop_simple_of_simple_lift Γ f hsimple F (congrFun hF) γ hγend hγ hp
  · exact simple_hyperbolicAxis_injOn Γ f hsimple F (congrFun hF) γ hγend hγ

end WP.Geometry.HyperbolicModel.FreeLoops
