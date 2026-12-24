import Papers.WP.Proof.Local.WeilPetersson.GeodesicCut
import Papers.WP.Proof.Geometry.ActualFiniteCutComponents
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! The literal PSL cut and the original SL finite singleton cut have
the same walls, components, and deck stabilizers. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Set WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.Representation
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Stage1.CoherentLift
open scoped UpperHalfPlane MatrixGroups Pointwise

variable {Γ : SurfaceGroup} (a : PSLAxis Γ) (l : SL2Lift (Deck Γ)) [IsCancelSMul l.group ℍ]

/-- Lift the same primitive real axis through the actual coherent deck lift. -/
def actualWPLiftedRawAxis : PrimitiveAxis (DeckGroup l.group) univ where
  deck := deckEquiv l.group (l.equivalence.symm a.deck)
  axis := a.axis
  isometry := a.isometry
  period := a.period
  period_pos := a.period_pos
  translates t := by
    rw [deckEquiv_apply, ← lift_action (Deck Γ) l, l.equivalence.apply_symm_apply]
    exact a.translates t
  in_domain _ := mem_univ _
  primitive d n hn hd := by
    let e := (deckEquiv l.group).symm.trans l.equivalence
    apply a.primitive (e d) n hn
    calc
      (e d) ^ n = e (d ^ n) := (map_pow _ _ _).symm
      _ = e (deckEquiv l.group (l.equivalence.symm a.deck)) := congrArg e hd
      _ = a.deck := by simp only [e, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
        MulEquiv.apply_symm_apply]

/-- The actual singleton label of the same lifted primitive cuff. -/
def actualWPLiftedCutClass : Classes.Primitive l.group :=
  Classes.classOf l.group (actualWPLiftedRawAxis a l)

local notation "c" => actualWPLiftedCutClass a l
local notation "F" => ({c} : Finset (Classes.Primitive l.group))

/-- Pulling the same physical trace to the effective cover gives the same
union of translated actual walls, with every translate occurring. -/
theorem actualWPLiftedSingleton_upstairsCut :
    FiniteCut.upstairsCut l.group F = translatedWalls a := by
  classical
  ext z
  constructor
  · rintro ⟨u, hu, hz⟩
    rw [Finset.mem_singleton] at hu
    subst u
    rw [actualWPLiftedCutClass, Classes.trace_classOf] at hz
    obtain ⟨x, ⟨t, rfl⟩, hProj⟩ := hz
    obtain ⟨d, hd⟩ := (OrbitSurface.projection_eq_iff l.group _ _).mp hProj
    refine mem_iUnion.mpr ⟨l.equivalence d, a.axis t, mem_range_self t, ?_⟩
    change ((l.equivalence d : Deck Γ) : PSL2) • a.axis t = z
    have hD : (d : SL(2, ℝ)) • a.axis t = z := hd
    exact (lift_action (Deck Γ) l d (a.axis t)).trans hD
  · intro hz
    obtain ⟨d, x, ⟨t, rfl⟩, h⟩ := mem_iUnion.mp hz
    refine ⟨c, Finset.mem_singleton_self _, ?_⟩
    rw [actualWPLiftedCutClass, Classes.trace_classOf]
    refine ⟨a.axis t, mem_range_self t, ?_⟩
    apply (OrbitSurface.projection_eq_iff l.group _ _).mpr
    refine ⟨l.equivalence.symm d, ?_⟩
    change ((l.equivalence.symm d : l.group) : SL(2, ℝ)) • a.axis t = z
    have hD : (d : PSL2) • a.axis t = z := h
    have hAct := lift_action (Deck Γ) l (l.equivalence.symm d) (a.axis t)
    rw [l.equivalence.apply_symm_apply] at hAct
    exact hAct.symm.trans hD

theorem actualWPLiftedSingleton_cutOpen :
    FiniteCut.cutOpen l.group F = cutComplement a :=
  congrArg Set.compl (actualWPLiftedSingleton_upstairsCut a l)

/-- At the same original upstairs point the two definitions of component
give literally the same open subset of the hyperbolic plane. -/
theorem actualWPLiftedSingleton_component (z : CutPoint a) :
    FiniteCut.cutComponent l.group F z.val = componentRegion a (ConnectedComponents.mk z) := by
  have hImage : connectedComponentIn (cutComplement a) z.val =
      Subtype.val '' connectedComponent z :=
    connectedComponentIn_eq_image z.property
  rw [FiniteCut.cutComponent, actualWPLiftedSingleton_cutOpen, hImage, componentRegion]
  apply congrArg (fun R : Set (CutPoint a) => Subtype.val '' R)
  apply Set.ext
  intro x
  exact ConnectedComponents.coe_eq_coe'.symm

/-- The original coherent lift maps the actual open-component stabilizer
onto the literal PSL stabilizer of that same open component. -/
theorem actualWPLiftedPieceStabilizer_map (z : CutPoint a) :
    (FiniteCut.pieceStabilizer l.group F z.val).map l.equivalence.toMonoidHom =
      componentStabilizer a (ConnectedComponents.mk z) := by
  ext d
  rw [Subgroup.mem_map_equiv, FiniteCut.pieceStabilizer, componentStabilizer,
    MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
    actualWPLiftedSingleton_component]
  let U := componentRegion a (ConnectedComponents.mk z)
  change (l.equivalence.symm d) • U = U ↔ d • U = U
  have hAction : (l.equivalence.symm d) • U = d • U := by
    change (fun x : ℍ => ((l.equivalence.symm d : l.group) : SL(2, ℝ)) • x) '' U =
      (fun x : ℍ => (d : PSL2) • x) '' U
    apply congrArg (fun g : ℍ → ℍ => g '' U)
    funext x
    rw [← lift_action (Deck Γ) l, l.equivalence.apply_symm_apply]
  rw [hAction]

/-- The literal PSL component group and the actual finite-cut piece group
are identified by the same coherent lift. -/
def actualWPLiftedPieceGroupEquiv (z : CutPoint a) :
    FiniteCut.pieceGroup l.group F z.val ≃* componentStabilizer a (ConnectedComponents.mk z) :=
  (((FiniteCut.pieceStabilizer l.group F z.val).equivMapOfInjective
    l.group.subtype Subtype.val_injective).symm.trans
    (l.equivalence.subgroupMap (FiniteCut.pieceStabilizer l.group F z.val))).trans
    (MulEquiv.subgroupCongr (actualWPLiftedPieceStabilizer_map a l z))

/-- The stabilizer isomorphism is the actual matrix projection. -/
theorem actualWPLiftedPieceGroupEquiv_projects (z : CutPoint a)
    (d : FiniteCut.pieceGroup l.group F z.val) :
    ((actualWPLiftedPieceGroupEquiv a l z d).val : PSL2) =
      (QuotientGroup.mk d.val : PSL2) := by
  let e := (FiniteCut.pieceStabilizer l.group F z.val).equivMapOfInjective
    l.group.subtype Subtype.val_injective
  change (l.equivalence (e.symm d).val : PSL2) = QuotientGroup.mk d.val
  rw [← l.projects]
  exact congrArg (fun y : FiniteCut.pieceGroup l.group F z.val => QuotientGroup.mk y.val)
    (e.apply_symm_apply d)

end WP.V5.GenuineChildCut
