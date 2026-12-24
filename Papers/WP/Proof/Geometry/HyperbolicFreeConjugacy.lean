import Papers.WP.Proof.Geometry.HyperbolicPrimitiveLoopMinimum

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.FreeLoops

open Axial Axial.Classification PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Free homotopy of actual closed loops gives conjugacy of their actual
deck endpoints; the conjugator is obtained by comparing their starting lifts. -/
theorem conjugate_of_freelyHomotopic (f g : ClosedLoop (OrbitSurface Γ))
    (h : f.FreelyHomotopic g) (F G : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map)
    (hG : OrbitSurface.projection Γ ∘ G = g.map) (γ δ : Γ)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) (hδ : G 1 = (δ : SL(2, ℝ)) • G 0) :
    ∃ c : Γ, δ = c * γ * c⁻¹ := by
  obtain ⟨H⟩ := h
  apply conjugate_of_closed_homotopy Γ H.toContinuousMap (fun t => H.prop t) F G
    (fun s => (H.apply_zero s).trans (congrFun hF s).symm)
    (fun s => (congrFun hG s).trans (H.apply_one s).symm) γ δ hγ hδ

/-- Reversal in the literal original ClosedLoop definition reverses the deck
endpoint, giving the original unoriented conjugacy relation. -/
theorem conjugateOrInverse_of_unorientedFreelyHomotopic
    (f g : ClosedLoop (OrbitSurface Γ)) (h : f.UnorientedFreelyHomotopic g)
    (F G : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map)
    (hG : OrbitSurface.projection Γ ∘ G = g.map) (γ δ : Γ)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) (hδ : G 1 = (δ : SL(2, ℝ)) • G 0) :
    ∃ c : Γ, δ = c * γ * c⁻¹ ∨ δ = c * γ⁻¹ * c⁻¹ := by
  rcases h with h | h
  · obtain ⟨c, hc⟩ := conjugate_of_freelyHomotopic Γ f g h F G hF hG γ δ hγ hδ
    exact ⟨c, Or.inl hc⟩
  · let G' : C(unitInterval, ℍ) := G.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩
    have hG' : OrbitSurface.projection Γ ∘ G' = g.reverse.map := by
      funext t
      exact congrFun hG (unitInterval.symm t)
    have hδ' : G' 1 = ((δ⁻¹ : Γ) : SL(2, ℝ)) • G' 0 := by
      change G (unitInterval.symm 1) = (δ : SL(2, ℝ))⁻¹ • G (unitInterval.symm 0)
      rw [unitInterval.symm_one, unitInterval.symm_zero, hδ, inv_smul_smul]
    obtain ⟨c, hc⟩ := conjugate_of_freelyHomotopic Γ f g.reverse h F G' hF hG' γ δ⁻¹ hγ hδ'
    refine ⟨c, Or.inr ?_⟩
    have hh := congrArg Inv.inv hc
    simpa only [inv_inv, mul_inv_rev, mul_assoc] using hh

/-- Actual primitive closed loops cannot be freely homotopic without being
the same previously constructed unoriented primitive class. -/
theorem class_eq_of_primitiveLoop_unorientedFreelyHomotopic
    (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (h : (primitiveLoop Γ u).UnorientedFreelyHomotopic (primitiveLoop Γ v)) :
    Classes.classOf Γ u = Classes.classOf Γ v := by
  obtain ⟨c, hc | hc⟩ := conjugateOrInverse_of_unorientedFreelyHomotopic Γ
    (primitiveLoop Γ u) (primitiveLoop Γ v) h (primitiveLift Γ u) (primitiveLift Γ v)
    rfl rfl ((deckEquiv Γ).symm u.deck) ((deckEquiv Γ).symm v.deck)
    (primitiveLift_endpoints Γ u) (primitiveLift_endpoints Γ v)
  · apply (Classes.class_eq_iff Γ u v).mpr
    refine ⟨deckEquiv Γ c, Or.inl ?_⟩
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using congrArg (deckEquiv Γ) hc
  · apply (Classes.class_eq_iff Γ u v).mpr
    refine ⟨deckEquiv Γ c, Or.inr ?_⟩
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using congrArg (deckEquiv Γ) hc

/-- Two actual positive axes for the same hyperbolic element differ only by
translation of the real parameter. -/
theorem axes_eq_shift (A : SL(2, ℝ)) (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b)
    (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q)
    (hA : ∀ t, A • a t = a (t + P)) (hB : ∀ t, A • b t = b (t + Q)) :
    ∃ s : ℝ, ∀ t, b t = a (t + s) := by
  have hhyper := AxisClassification.hyperbolic_of_positive_axis A a ha P hP hA
  obtain ⟨sa, hsa⟩ := Uniqueness.axis_eq_shift A hhyper a ha P hP hA
  obtain ⟨sb, hsb⟩ := Uniqueness.axis_eq_shift A hhyper b hb Q hQ hB
  refine ⟨sb - sa, fun t => ?_⟩
  rw [hsb, hsa]
  congr 1
  ring

/-- Shifting the origin of a continuous periodic parametrization gives a
literal free homotopy through closed loops. -/
theorem freelyHomotopic_of_parameter_shift {X : Type*} [TopologicalSpace X]
    (a : ℝ → X) (ha : Continuous a) (P s : ℝ) (hperiod : Function.Periodic a P)
    (f g : ClosedLoop X) (hf : ∀ t : unitInterval, f.map t = a ((t : ℝ) * P))
    (hg : ∀ t : unitInterval, g.map t = a ((t : ℝ) * P + s)) : f.FreelyHomotopic g := by
  exact ⟨periodic_parameter_homotopy a ha P s hperiod f.map g.map hf hg⟩

/-- The original unoriented deck-conjugacy relation produces an actual free
homotopy of the actual projected primitive closed curves. -/
theorem primitiveLoop_unorientedFreelyHomotopic_of_relation
    (u v : PrimitiveAxis (DeckGroup Γ) univ) (hrel : conjugateOrInverse u.deck v.deck) :
    (primitiveLoop Γ u).UnorientedFreelyHomotopic (primitiveLoop Γ v) := by
  let γ := (deckEquiv Γ).symm u.deck
  let δ := (deckEquiv Γ).symm v.deck
  have hu : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hv : v.deck = deckEquiv Γ δ := ((deckEquiv Γ).apply_symm_apply v.deck).symm
  have hγ (t : ℝ) : (γ : SL(2, ℝ)) • u.axis t = u.axis (t + u.period) := by
    simpa only [hu, deckEquiv_apply] using u.translates t
  have hδ (t : ℝ) : (δ : SL(2, ℝ)) • v.axis t = v.axis (t + v.period) := by
    simpa only [hv, deckEquiv_apply] using v.translates t
  have hperiod := (primitiveAxis_period_isLeast Γ u).1.2
  have hp : v.period = u.period := (primitiveAxis_period_compatible Γ u v hrel).symm
  obtain ⟨c, hc | hc⟩ := conjugateOrInverse_pullback Γ hrel
  · have hc' : (δ : SL(2, ℝ)) = (c : SL(2, ℝ)) * (γ : SL(2, ℝ)) * (c : SL(2, ℝ))⁻¹ :=
      congrArg Subtype.val hc
    have hca : Isometry (fun t => (c : SL(2, ℝ)) • u.axis t) :=
      (isometry_smul ℍ (c : SL(2, ℝ))).comp u.isometry
    have hct (t : ℝ) : (δ : SL(2, ℝ)) • ((c : SL(2, ℝ)) • u.axis t) =
        (c : SL(2, ℝ)) • u.axis (t + u.period) := by
      rw [hc', mul_smul, mul_smul, inv_smul_smul, hγ]
    obtain ⟨s, hs⟩ := axes_eq_shift δ _ v.axis hca v.isometry u.period v.period
      u.period_pos v.period_pos hct hδ
    apply Or.inl
    apply freelyHomotopic_of_parameter_shift (OrbitSurface.projection Γ ∘ u.axis)
      ((OrbitSurface.continuous_projection Γ).comp u.isometry.continuous)
      u.period s hperiod (primitiveLoop Γ u) (primitiveLoop Γ v) (fun _ => rfl)
    intro t
    change OrbitSurface.projection Γ (v.axis ((t : ℝ) * v.period)) = _
    rw [hp, hs]
    exact OrbitSurface.projection_smul Γ c _
  · have hc' : (δ : SL(2, ℝ)) =
        (c : SL(2, ℝ)) * (γ : SL(2, ℝ))⁻¹ * (c : SL(2, ℝ))⁻¹ := congrArg Subtype.val hc
    have hrev : Isometry (fun t : ℝ => u.axis (-t)) := u.isometry.comp
      (Isometry.of_dist_eq (fun s t => by simp only [dist_neg_neg]))
    have hca : Isometry (fun t : ℝ => (c : SL(2, ℝ)) • u.axis (-t)) :=
      (isometry_smul ℍ (c : SL(2, ℝ))).comp hrev
    have hct (t : ℝ) : (δ : SL(2, ℝ)) • ((c : SL(2, ℝ)) • u.axis (-t)) =
        (c : SL(2, ℝ)) • u.axis (-(t + u.period)) := by
      rw [hc', mul_smul, mul_smul, inv_smul_smul,
        Uniqueness.inverse_axis_translates γ u.axis u.period hγ]
    obtain ⟨s, hs⟩ := axes_eq_shift δ _ v.axis hca v.isometry u.period v.period
      u.period_pos v.period_pos hct hδ
    apply Or.inr
    apply freelyHomotopic_of_parameter_shift (OrbitSurface.projection Γ ∘ u.axis)
      ((OrbitSurface.continuous_projection Γ).comp u.isometry.continuous)
      u.period (-u.period - s) hperiod (primitiveLoop Γ u) (primitiveLoop Γ v).reverse
      (fun _ => rfl)
    intro t
    change OrbitSurface.projection Γ (v.axis ((1 - (t : ℝ)) * v.period)) = _
    rw [hp, hs]
    refine (OrbitSurface.projection_smul Γ c _).trans ?_
    change OrbitSurface.projection Γ (u.axis (-((1 - (t : ℝ)) * u.period + s))) =
      OrbitSurface.projection Γ (u.axis ((t : ℝ) * u.period + (-u.period - s)))
    congr 2
    ring

/-- Exact unoriented free-homotopy classification of the actual primitive
closed geodesics, in the literal original ClosedLoop interface. -/
theorem primitiveLoop_unorientedFreelyHomotopic_iff
    (u v : PrimitiveAxis (DeckGroup Γ) univ) :
    (primitiveLoop Γ u).UnorientedFreelyHomotopic (primitiveLoop Γ v) ↔
      Classes.classOf Γ u = Classes.classOf Γ v := by
  constructor
  · exact class_eq_of_primitiveLoop_unorientedFreelyHomotopic Γ u v
  · intro h
    exact primitiveLoop_unorientedFreelyHomotopic_of_relation Γ u v
      ((Classes.class_eq_iff Γ u v).mp h)

end WP.Geometry.HyperbolicModel.FreeLoops
