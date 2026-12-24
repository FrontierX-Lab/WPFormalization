import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorEquivalence
import Papers.WP.Proof.Topology.ActualFiniteCutAmbientPrimitiveProjection
import Papers.WP.Proof.Critical.ShortConfigurationIntrinsicSimpleLift

/-! One-period simplicity is preserved and reflected by the exact
ambient and intrinsic cut catalogues. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge WP.External.HyperbolicPacking
open WP.Critical.ShortConfiguration

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "U" => cutComponent Δ F z
local notation "Ω" => ambientComponentImage Δ F z

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
/-- Inside one open chamber the two quotients have exactly the same point
fibres. The ambient equality supplies a return in the actual chamber deck. -/
theorem interior_chamber_projection_eq_iff {x y : ℍ} (hx : x ∈ U) (hy : y ∈ U) :
    OrbitSurface.projection Δ x = OrbitSurface.projection Δ y ↔
      OrbitSurface.projection Γ x = OrbitSurface.projection Γ y := by
  constructor
  · intro h
    obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff Δ x y).mp h
    have hD := mem_pieceStabilizer_of_point Δ F z d x hx (hd.symm ▸ hy)
    let d' : Γ := ⟨d,Subgroup.mem_map.mpr ⟨d,hD,rfl⟩⟩
    exact (OrbitSurface.projection_eq_iff Γ x y).mpr ⟨d',hd⟩
  · exact congrArg (ambientMap Δ F z)

omit [DiscreteTopology Δ] in
theorem projectedAxis_simple_of_same_class
    (u v : PrimitiveAxis (DeckGroup Δ) univ) (he : Classes.classOf Δ u = Classes.classOf Δ v)
    (hu : InjOn (OrbitSurface.projection Δ ∘ u.axis) (Ico 0 u.period)) :
    InjOn (OrbitSurface.projection Δ ∘ v.axis) (Ico 0 v.period) := by
  have hP : u.period = v.period := by
    rw [← Classes.length_classOf Δ u,he,Classes.length_classOf Δ v]
  obtain ⟨s,b,hMap⟩ := IntrinsicBoundary.projectedAxes_parameter_map Δ v u
    ((Classes.class_eq_iff Δ v u).mp he.symm)
  have hperiod : Function.Periodic (OrbitSurface.projection Δ ∘ u.axis) u.period := by
    intro t
    let d := (deckEquiv Δ).symm u.deck
    have ht := u.translates t
    rw [show u.deck = deckEquiv Δ d from ((deckEquiv Δ).apply_symm_apply u.deck).symm,
      deckEquiv_apply] at ht
    change OrbitSurface.projection Δ (u.axis (t + u.period)) =
      OrbitSurface.projection Δ (u.axis t)
    rw [← ht]
    exact OrbitSurface.projection_smul Δ d (u.axis t)
  rw [← hP]
  exact (periodic_injOn_ico_phase _ _ u.period_pos hperiod hu s b).congr (fun t _ => (hMap t).symm)

/-- The bijection preserves and reflects simplicity with the usual
representatives and the same actual period on each side. -/
theorem interiorCutPrimitiveEquiv_simple_iff (c : InteriorCutPrimitive Δ F z) :
    let d := (interiorCutPrimitiveEquiv Δ F z hz c).val
    InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ d).axis)
      (Ico 0 (Classes.length Δ d)) ↔
    InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c.val).axis)
      (Ico 0 (Classes.length Γ c.val)) := by
  intro d
  let u := Classes.representative Γ c.val
  have hU := interiorCutPrimitive_axis_subset Δ F z hz c
  let v := promoteInteriorCutAxis Δ F z u hU
  let w := Classes.representative Δ d
  have he : Classes.classOf Δ v = Classes.classOf Δ w :=
    (Classes.class_representative Δ d).symm
  have hFibre (p q : ℝ) : OrbitSurface.projection Δ (v.axis p) = OrbitSurface.projection Δ (v.axis q) ↔
      OrbitSurface.projection Γ (u.axis p) = OrbitSurface.projection Γ (u.axis q) :=
    interior_chamber_projection_eq_iff Δ F z (hU (mem_range_self p)) (hU (mem_range_self q))
  change InjOn (OrbitSurface.projection Δ ∘ w.axis) (Ico 0 w.period) ↔
    InjOn (OrbitSurface.projection Γ ∘ u.axis) (Ico 0 u.period)
  constructor
  · intro hw p hp q hq h
    exact projectedAxis_simple_of_same_class Δ w v he.symm hw hp hq ((hFibre p q).mpr h)
  · intro hu
    apply projectedAxis_simple_of_same_class Δ v w he
    intro p hp q hq h
    exact hu hp hq ((hFibre p q).mp h)

end WP.Geometry.HyperbolicModel.FiniteCut
