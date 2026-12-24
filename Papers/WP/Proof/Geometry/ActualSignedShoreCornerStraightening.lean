import Papers.WP.Proof.Geometry.ActualSeparatingCuffTwoArcCrossings
import Papers.WP.Proof.Geometry.ActualTwoCyclicNestedShoreCrossings
import Papers.WP.Proof.Geometry.ActualNestedCutDeckHyperbolic
import Papers.WP.Proof.Geometry.HyperbolicSimpleRepresentativeInvariant

/-! Actual corner loops with genuine nested signed cuffs straighten to
simple original primitive axes with their literal closing matrices. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial Axial.Classification MarkedCut FreeLoops
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry

variable (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ] [DiscreteTopology Δ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ e ∈ F, c ≠ e → Disjoint (Classes.trace Δ c) (Classes.trace Δ e))
  (c : Classes.Primitive Δ) (hc : c ∈ F)

local notation "π" => OrbitSurface.projection Δ

include hs hd hc in
private theorem original_axis_range_eq_cut_lift_of_trace_subset
    (a : ℝ → ℍ) (ha : Isometry a) (g : Δ) (s : ℝ) (hx : a s ∈ axisLift Δ c g)
    (hTrace : π '' range a ⊆ Classes.trace Δ c) :
    range a = axisLift Δ c g := by
  obtain ⟨r,hr,hBox⟩ := cut_line_neighborhood Δ F hs hd (axisLift Δ c g) ⟨c,hc,g,rfl⟩ (a s) hx
  let t := s + r/2
  have ht : a t ∈ ball (a s) r := by
    rw [mem_ball,ha.dist_eq,Real.dist_eq]
    change |s+r/2-s| < r
    rw [show s+r/2-s = r/2 by ring,abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have htCut : a t ∈ upstairsCut Δ F := ⟨c,hc,hTrace (mem_image_of_mem _ (mem_range_self t))⟩
  have ht' : a t ∈ axisLift Δ c g := (hBox.subset ⟨ht,htCut⟩).2
  have hNe : a s ≠ a t := fun e => (lt_add_of_pos_right s (half_pos hr)).ne (ha.injective e)
  rw [axisLift_eq_normalized] at hx ht' ⊢
  exact line_range_eq_of_two_points a (conjugateAxis (liftFrame Δ c g)) ha
    (isometry_conjugateAxis _) hNe (mem_range_self s) (mem_range_self t) hx ht'

include hs hd hc in
/-- The strict nested original cuff advance establishes hyperbolicity,
so actual simple-loop straightening uses the same closing deck matrix. -/
theorem actual_nested_shore_simple_corner_straightens
    (f : ClosedLoop (OrbitSurface Δ)) (hf : f.Simple)
    (ρ : C(unitInterval, ℍ)) (hρ : π ∘ ρ = f.map)
    (d : Δ) (hEnd : ρ 1 = (d : SL(2, ℝ)) • ρ 0)
    (g : Δ) (b : Bool) (q : ℍ)
    (hNest : originalOpenCutSide Δ c (d * g) b ⊆ originalOpenCutSide Δ c g b)
    (hq₀ : q ∈ originalOpenCutSide Δ c g b) (hq₁ : q ∉ originalOpenCutSide Δ c (d * g) b) :
    ∃ A : PrimitiveAxis (DeckGroup Δ) univ, A.deck = deckEquiv Δ d ∧
      InjOn (π ∘ A.axis) (Ico 0 A.period) ∧ f.FreelyHomotopic (primitiveLoop Δ A) ∧
      π '' range A.axis ≠ Classes.trace Δ c ∧
      ((π '' range A.axis) ∩ Classes.trace Δ c).Nonempty := by
  have hHyper := actual_strict_nested_cut_deck_is_hyperbolic Δ F hs hd c hc g d b q hNest hq₀ hq₁
  have hPrimitive := primitive_of_simple_hyperbolic_lift Δ f hf ρ (congrFun hρ) d hEnd hHyper
  let A := primitiveAxis Δ d hHyper hPrimitive
  have hHom := freelyHomotopic_primitiveLoop_of_lift Δ f ρ hρ d hEnd hHyper hPrimitive
  have hRev : (primitiveLoop Δ A).UnorientedFreelyHomotopic f := by
    obtain ⟨H⟩ := hHom
    exact Or.inl ⟨H.symm⟩
  have hSimple := primitiveAxis_simple_representative Δ A f hf hRev
  have hStep (t : ℝ) : d • A.axis t = A.axis (t + A.period) := by
    exact hyperbolicAxis_translates (d : SL(2, ℝ)) hHyper t
  have hDeck : d ∈ MulAction.stabilizer Δ (range A.axis) := by
    apply MulAction.mem_stabilizer_iff.mpr
    change (fun x : ℍ => d • x) '' range A.axis = range A.axis
    ext p
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨t + A.period,(hStep t).symm⟩
    · rintro ⟨t,rfl⟩
      refine ⟨A.axis (t - A.period),mem_range_self _,?_⟩
      change d • A.axis (t - A.period) = A.axis t
      rw [hStep,sub_add_cancel]
  obtain ⟨x,hx,hxL⟩ := actual_invariant_line_meets_nested_cut_wall Δ F c hc g d b q
    hNest hq₀ hq₁ (range A.axis) (isConnected_range A.isometry.continuous) hDeck
  have hNe : π '' range A.axis ≠ Classes.trace Δ c := by
    intro hEq
    obtain ⟨s,hs₀⟩ := hx
    have hRange := original_axis_range_eq_cut_lift_of_trace_subset Δ F hs hd c hc A.axis
      A.isometry g s (hs₀.symm ▸ hxL) hEq.subset
    have hStable := MulAction.mem_stabilizer_iff.mp hDeck
    change (fun x : ℍ => d • x) '' range A.axis = range A.axis at hStable
    rw [hRange,original_cutAxisLift_translate] at hStable
    have hSign := original_same_line_cut_sign Δ c (d*g) g hStable q
    exact hq₁ ⟨hStable.symm ▸ hq₀.1,hSign.trans hq₀.2⟩
  exact ⟨A,rfl,hSimple,hHom,hNe,π x,mem_image_of_mem _ hx,
    (projection_axisLift Δ c g).subset (mem_image_of_mem _ hxL)⟩

include hs hd hc in
/-- A simple corner loop through a true opposite-shore interval and the
closing old cuff rail has a genuine axial straightening that intersects the cuff. -/
theorem actual_one_arc_opposite_shore_corner_straightens
    (a : ℝ → ℍ) (ha : Isometry a) (s t : ℝ) (hst : s < t) (g d : Δ)
    (hs₀ : a s ∈ axisLift Δ c g) (ht : a t ∈ axisLift Δ c (d * g))
    (hOff : π (a ((s + t) / 2)) ∉ Classes.trace Δ c)
    (hOpp : cutLiftSide Δ (a ((s + t) / 2)) c g ≠
      cutLiftSide Δ (a ((s + t) / 2)) c (d * g))
    (f : ClosedLoop (OrbitSurface Δ)) (hf : f.Simple)
    (ρ : C(unitInterval, ℍ)) (hρ : π ∘ ρ = f.map) (hEnd : ρ 1 = (d : SL(2, ℝ)) • ρ 0) :
    ∃ A : PrimitiveAxis (DeckGroup Δ) univ, A.deck = deckEquiv Δ d ∧
      InjOn (π ∘ A.axis) (Ico 0 A.period) ∧ f.FreelyHomotopic (primitiveLoop Δ A) ∧
      π '' range A.axis ≠ Classes.trace Δ c ∧
      ((π '' range A.axis) ∩ Classes.trace Δ c).Nonempty := by
  obtain ⟨b,hNest,hq₀,hq₁⟩ :=
    actual_opposite_shore_arc_gives_nested_advance Δ F hs c hc a ha s t hst g d hs₀ ht hOff hOpp
  exact actual_nested_shore_simple_corner_straightens Δ F hs hd c hc f hf ρ hρ d hEnd g b _
    hNest hq₀ hq₁

set_option maxHeartbeats 820000 in
-- The regular finite-cut chart identifies the actual forward signs at both original contacts.
/-- Two successive arcs in distinct sides of an original separating
cuff yield a simple primitive straightening of the corner loop and
at least two physical crossings with the old cuff. -/
theorem actual_two_arc_separating_corner_straightens
    (hDifferent : ((globalSideEquiv Δ F hs hd).symm (⟨c, hc⟩, false)).1 ≠
      ((globalSideEquiv Δ F hs hd).symm (⟨c, hc⟩, true)).1)
    (a : ℝ → ℍ) (ha : Isometry a) (s₀ s₁ s₂ : ℝ) (h₀₁ : s₀ < s₁) (h₁₂ : s₁ < s₂)
    (g u d : Δ) (hs₀ : a s₀ ∈ axisLift Δ c g) (hs₁ : a s₁ ∈ axisLift Δ c u)
    (hs₂ : a s₂ ∈ axisLift Δ c (d * g))
    (hInt₀ : ∀ q ∈ Ioo s₀ s₁, π (a q) ∉ cutTrace Δ F)
    (hInt₁ : ∀ q ∈ Ioo s₁ s₂, π (a q) ∉ cutTrace Δ F)
    (f : ClosedLoop (OrbitSurface Δ)) (hf : f.Simple)
    (ρ : C(unitInterval, ℍ)) (hρ : π ∘ ρ = f.map) (hEnd : ρ 1 = (d : SL(2, ℝ)) • ρ 0) :
    ∃ A : PrimitiveAxis (DeckGroup Δ) univ, A.deck = deckEquiv Δ d ∧
      InjOn (π ∘ A.axis) (Ico 0 A.period) ∧ f.FreelyHomotopic (primitiveLoop Δ A) ∧
      π '' range A.axis ≠ Classes.trace Δ c ∧
      ((π '' range A.axis) ∩ Classes.trace Δ c).Nontrivial := by
  obtain ⟨b,h₁,h₂,hq₀,hq₀',hq₁,hq₁'⟩ :=
    actual_two_consecutive_separating_cuff_arcs_give_nested_shores Δ F hs hd c hc hDifferent
      a ha s₀ s₁ s₂ h₀₁ h₁₂ g u d hs₀ hs₁ hs₂ hInt₀ hInt₁
  let q₀ := a ((s₀ + s₁) / 2)
  let q₁ := a ((s₁ + s₂) / 2)
  obtain ⟨A,hDeck,hSimple,hHom,hNe,_⟩ :=
    actual_nested_shore_simple_corner_straightens Δ F hs hd c hc f hf ρ hρ d hEnd g b q₀
      (h₂.trans h₁) hq₀ (fun h => hq₀' (h₂ h))
  have hd' : (deckEquiv Δ).symm A.deck = d :=
    (congrArg (deckEquiv Δ).symm hDeck).trans ((deckEquiv Δ).symm_apply_apply _)
  refine ⟨A,hDeck,hSimple,hHom,hNe,?_⟩
  apply actual_simple_primitive_two_nested_shores_cross_twice_or_more Δ F c hc (hs c hc)
    A hSimple g u b q₀ q₁ h₁ _ hq₀ hq₀' hq₁
  · rwa [hd']
  · rwa [hd']

end WP.Geometry.HyperbolicModel.FiniteCut
