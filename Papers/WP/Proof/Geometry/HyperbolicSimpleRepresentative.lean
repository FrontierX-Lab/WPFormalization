import Papers.WP.Proof.Geometry.HyperbolicSimplePrimitive

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.FreeLoops

open PrimitiveAxisBridge

/-- Reverse the parameter in an actual closed-loop homotopy. -/
theorem freelyHomotopic_reverse {X : Type*} [TopologicalSpace X]
    (f g : ClosedLoop X) (h : f.FreelyHomotopic g) :
    f.reverse.FreelyHomotopic g.reverse := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toFun := fun p => H (p.1, unitInterval.symm p.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
    map_zero_left := fun t => H.apply_zero (unitInterval.symm t)
    map_one_left := fun t => H.apply_one (unitInterval.symm t)
    prop' := ?_
  }⟩
  intro t
  change H (t, unitInterval.symm 0) = H (t, unitInterval.symm 1)
  rw [unitInterval.symm_zero, unitInterval.symm_one]
  exact (H.prop t).symm

/-- Compose the literal unoriented relation with a literal free homotopy. -/
theorem unorientedFreelyHomotopic_trans_freelyHomotopic {X : Type*} [TopologicalSpace X]
    (f g h : ClosedLoop X) (hfg : f.UnorientedFreelyHomotopic g)
    (hgh : g.FreelyHomotopic h) : f.UnorientedFreelyHomotopic h := by
  rcases hfg with hfg | hfg
  · obtain ⟨H⟩ := hfg
    obtain ⟨G⟩ := hgh
    exact Or.inl ⟨H.trans G⟩
  · obtain ⟨H⟩ := hfg
    obtain ⟨G⟩ := freelyHomotopic_reverse g h hgh
    exact Or.inr ⟨H.trans G⟩

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original simple and positive-homotopy-length premises give an actual
primitive geodesic representative on the same surface, with exact actual length
and minimality against every continuous loop in its unoriented free class. -/
theorem exists_primitive_representative_of_simple_positive
    (f : ClosedLoop (OrbitSurface Γ)) (hsimple : f.Simple)
    (hpositive : f.PositiveHomotopyLength) :
    ∃ u : PrimitiveAxis (DeckGroup Γ) univ,
      (primitiveLoop Γ u).FreelyHomotopic f ∧
      (primitiveLoop Γ u).length = ENNReal.ofReal u.period ∧
      ∀ g : ClosedLoop (OrbitSurface Γ),
        (primitiveLoop Γ u).UnorientedFreelyHomotopic g →
          ENNReal.ofReal u.period ≤ g.length := by
  obtain ⟨F, γ, hF, hγ, hhyper⟩ :=
    exists_hyperbolic_deck_lift_of_positiveHomotopyLength Γ f hpositive
  have hprimitive := primitive_of_simple_hyperbolic_lift Γ f hsimple F
    (congrFun hF) γ hγ hhyper
  let u := primitiveAxis Γ γ hhyper hprimitive
  obtain ⟨H⟩ := freelyHomotopic_primitiveLoop_of_lift Γ f F hF γ hγ hhyper hprimitive
  exact ⟨u, ⟨H.symm⟩, primitiveLoop_length Γ u,
    primitiveLoop_length_minimal Γ u⟩

/-- Representative existence in the actual unoriented primitive conjugacy
quotient, in the exact direction required by the original representative field.
The chosen raw axis is the existing quotient representative, not a new curve type. -/
theorem exists_primitive_class_of_simple_positive
    (f : ClosedLoop (OrbitSurface Γ)) (hsimple : f.Simple)
    (hpositive : f.PositiveHomotopyLength) :
    ∃ c : Classes.Primitive Γ,
      (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic f ∧
      (primitiveLoop Γ (Classes.representative Γ c)).length =
        ENNReal.ofReal (Classes.length Γ c) ∧
      ∀ g : ClosedLoop (OrbitSurface Γ),
        (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic g →
          ENNReal.ofReal (Classes.length Γ c) ≤ g.length := by
  obtain ⟨u, huf, _, _⟩ := exists_primitive_representative_of_simple_positive Γ f hsimple hpositive
  let c := Classes.classOf Γ u
  have hvu : (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic
      (primitiveLoop Γ u) :=
    (primitiveLoop_unorientedFreelyHomotopic_iff Γ _ _).mpr (Classes.class_representative Γ c)
  refine ⟨c, unorientedFreelyHomotopic_trans_freelyHomotopic _ _ _ hvu huf, ?_, ?_⟩
  · exact class_loop_length Γ c
  · exact primitiveLoop_length_minimal Γ (Classes.representative Γ c)

end WP.Geometry.HyperbolicModel.FreeLoops
