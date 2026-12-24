import Papers.WP.Proof.Geometry.HyperbolicSimpleGeodesic
import Papers.WP.Proof.Geometry.HyperbolicAxisCongruence

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.FreeLoops

/-- Original loops are equal when their actual maps are equal. -/
theorem closedLoop_eq_of_map_eq {X : Type*} [TopologicalSpace X]
    (f g : ClosedLoop X) (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Literal reversal of the original interval parametrization is involutive. -/
theorem closedLoop_reverse_reverse {X : Type*} [TopologicalSpace X] (f : ClosedLoop X) :
    f.reverse.reverse = f := by
  apply closedLoop_eq_of_map_eq
  apply ContinuousMap.ext
  intro t
  change f.map ⟨1 - (1 - (t : ℝ)), _⟩ = f.map t
  congr 1
  apply Subtype.ext
  ring

/-- Composition for the original unoriented free homotopy relation,
including reversal in both input homotopies. -/
theorem unorientedFreelyHomotopic_trans {X : Type*} [TopologicalSpace X]
    (f g h : ClosedLoop X) (hfg : f.UnorientedFreelyHomotopic g)
    (hgh : g.UnorientedFreelyHomotopic h) : f.UnorientedFreelyHomotopic h := by
  rcases hgh with hgh | hgh
  · exact unorientedFreelyHomotopic_trans_freelyHomotopic f g h hfg hgh
  · rcases hfg with hfg | hfg
    · obtain ⟨H⟩ := hfg
      obtain ⟨G⟩ := hgh
      exact Or.inr ⟨H.trans G⟩
    · have hrev := freelyHomotopic_reverse g h.reverse hgh
      rw [closedLoop_reverse_reverse] at hrev
      obtain ⟨H⟩ := hfg
      obtain ⟨G⟩ := hrev
      exact Or.inl ⟨H.trans G⟩

/-- The original positive homotopy-length condition transfers across the
original unoriented free homotopy relation, with its same metric lower bound. -/
theorem positiveHomotopyLength_of_unorientedFreelyHomotopic {X : Type*} [MetricSpace X]
    (f g : ClosedLoop X) (hf : f.PositiveHomotopyLength)
    (hfg : f.UnorientedFreelyHomotopic g) : g.PositiveHomotopyLength := by
  obtain ⟨ε, hε, hf⟩ := hf
  exact ⟨ε, hε, fun h hgh => hf h (unorientedFreelyHomotopic_trans f g h hfg hgh)⟩

open Axial Axial.Classification PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original simple-representative conclusion for every actual raw
PrimitiveAxis. Only the original Simple and unoriented free-homotopy
premises are required; positivity, hyperbolicity and primitivity of the lift
are derived, and the chosen axis origin and orientation are arbitrary. -/
theorem primitiveAxis_simple_representative
    (u : PrimitiveAxis (DeckGroup Γ) univ) (f : ClosedLoop (OrbitSurface Γ))
    (hsimple : f.Simple) (huf : (primitiveLoop Γ u).UnorientedFreelyHomotopic f) :
    Set.InjOn (OrbitSurface.projection Γ ∘ u.axis) (Ico 0 u.period) := by
  have hpositive := positiveHomotopyLength_of_unorientedFreelyHomotopic _ _
    (primitiveLoop_positiveHomotopyLength Γ u) huf
  obtain ⟨F, γ, hF, hend, hγ⟩ :=
    exists_hyperbolic_deck_lift_of_positiveHomotopyLength Γ f hpositive
  have hp := primitive_of_simple_hyperbolic_lift Γ f hsimple F (congrFun hF) γ hend hγ
  let v := primitiveAxis Γ γ hγ hp
  have hfv : f.FreelyHomotopic (primitiveLoop Γ v) :=
    freelyHomotopic_primitiveLoop_of_lift Γ f F hF γ hend hγ hp
  have huv := unorientedFreelyHomotopic_trans_freelyHomotopic _ _ _ huf hfv
  have hrel : conjugateOrInverse v.deck u.deck := Classes.relation_symm Γ
    ((Classes.class_eq_iff Γ u v).mp ((primitiveLoop_unorientedFreelyHomotopic_iff Γ u v).mp huv))
  have hv : ∀ s t, OrbitSurface.projection Γ (v.axis s) = OrbitSurface.projection Γ (v.axis t) →
      ∃ n : ℤ, t = s + n * v.period :=
    projected_hyperbolicAxis_congruence Γ f hsimple F (congrFun hF) γ hend hγ hp
  exact injOn_Ico_of_period_congruence (OrbitSurface.projection Γ ∘ u.axis) u.period u.period_pos
    (primitiveAxis_congruence_of_relation Γ v u hrel hv)

/-- The same exact statement for the actual unoriented primitive conjugacy
quotient and its existing chosen representative. This is the original
SimpleTrace expression before packaging the still-incomplete short spectrum. -/
theorem primitiveClass_simple_representative (c : Classes.Primitive Γ)
    (f : ClosedLoop (OrbitSurface Γ)) (hsimple : f.Simple)
    (hcf : (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic f) :
    Set.InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)) :=
  primitiveAxis_simple_representative Γ (Classes.representative Γ c) f hsimple hcf

end WP.Geometry.HyperbolicModel.FreeLoops
