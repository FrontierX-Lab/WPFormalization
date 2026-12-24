import Papers.WP.Proof.Local.CutPairInterior.Interior

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CutPairInterior
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.External.HyperbolicPacking

variable (Delta : Subgroup SL(2,ℝ)) [IsCancelSMul Delta ℍ]

/-- An original primitive axis in the actual open cut lift has its ORIGINAL
matrix generator in the actual whole stabilizer. Only inclusion is asserted. -/
theorem original_deck_mem_pieceGroup
    (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (u : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis ⊆ cutComponent Delta F z) :
    (((deckEquiv Delta).symm u.deck : Delta) : SL(2,ℝ)) ∈ pieceGroup Delta F z := by
  let g : Delta := (deckEquiv Delta).symm u.deck
  have hdeck : u.deck=deckEquiv Delta g := ((deckEquiv Delta).apply_symm_apply u.deck).symm
  have hg : g • u.axis 0 ∈ cutComponent Delta F z := by
    change (g : SL(2,ℝ)) • u.axis 0 ∈ _
    have ht:=u.translates 0
    rw [hdeck,deckEquiv_apply] at ht
    rw [ht]
    exact hu (mem_range_self _)
  exact Subgroup.mem_map.mpr ⟨g,
    mem_pieceStabilizer_of_point Delta F z g (u.axis 0) (hu (mem_range_self 0)) hg,rfl⟩

/-- Restrict the SAME original axis and physical period to the true component
stabilizer. Ambient primitivity implies component primitivity; no new period,
class, or generator is selected. -/
def originalInteriorAxis
    (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (u : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis ⊆ cutComponent Delta F z) :
    PrimitiveAxis (DeckGroup (pieceGroup Delta F z)) univ := by
  let g : Delta := (deckEquiv Delta).symm u.deck
  let gK : pieceGroup Delta F z := ⟨g,original_deck_mem_pieceGroup Delta F z u hu⟩
  have hdeck : u.deck=deckEquiv Delta g := ((deckEquiv Delta).apply_symm_apply u.deck).symm
  refine { deck:=deckEquiv (pieceGroup Delta F z) gK
           axis:=u.axis
           isometry:=u.isometry
           period:=u.period
           period_pos:=u.period_pos
           translates:=?_
           in_domain:=fun _=>mem_univ _
           primitive:=?_ }
  · intro t
    rw [deckEquiv_apply]
    have ht:=u.translates t
    rw [hdeck,deckEquiv_apply] at ht
    exact ht
  · intro d m hm he
    let dK : pieceGroup Delta F z := (deckEquiv (pieceGroup Delta F z)).symm d
    let dA : Delta := ⟨dK,pieceGroup_le Delta F z dK.property⟩
    have hdK : dK^m=gK := by
      have hh:=congrArg (deckEquiv (pieceGroup Delta F z)).symm he
      simpa only [map_pow,MulEquiv.symm_apply_apply] using hh
    apply u.primitive (deckEquiv Delta dA) m hm
    rw [←map_pow,hdeck]
    apply congrArg (deckEquiv Delta)
    apply Subtype.ext
    exact congrArg (fun x : pieceGroup Delta F z=>(x:SL(2,ℝ))) hdK

@[simp] theorem originalInteriorAxis_axis
    (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (u : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis ⊆ cutComponent Delta F z) :
    (originalInteriorAxis Delta F z u hu).axis=u.axis := rfl

@[simp] theorem originalInteriorAxis_period
    (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (u : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis ⊆ cutComponent Delta F z) :
    (originalInteriorAxis Delta F z u hu).period=u.period := rfl

omit [IsCancelSMul Delta ℍ] in
/-- ALL parameter fibres of these two original axes agree in the component
and the ambient quotient. In particular no extra crossing or identification
is introduced or lost at a self-paired boundary seam. -/
theorem original_axis_pair_projection_fibres
    (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (u v : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis ⊆ cutComponent Delta F z)
    (hv : range v.axis ⊆ cutComponent Delta F z) (s t : ℝ) :
    OrbitSurface.projection (pieceGroup Delta F z) (u.axis s)=
        OrbitSurface.projection (pieceGroup Delta F z) (v.axis t) ↔
      OrbitSurface.projection Delta (u.axis s)=OrbitSurface.projection Delta (v.axis t) :=
  component_projection_eq_iff Delta F z _ _ (hu (mem_range_self s)) (hv (mem_range_self t))

end WP.V5.Local.CutPairInterior
