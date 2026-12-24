import Papers.WP.Proof.Geometry.CoherentSL.Area
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveClasses

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Joint Set
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge

lemma deckAction_eq_source (S : QuotientSurface.{u}) (l : SL2Lift (sourceDeck S)) (a : l.group) :
    deckAction l.group a = (sourceDeckLiftEquiv S l a).val := by
  apply IsometryEquiv.ext
  intro z
  exact (sourceDeckLiftEquiv_action S l a z).symm

/-- The chosen SL action has exactly the original isometry-image subgroup,
not merely an abstractly isomorphic new deck group. -/
theorem source_deck_image_eq (S : QuotientSurface.{u}) (l : SL2Lift (sourceDeck S)) :
    DeckGroup l.group=S.Γ := by
  ext δ
  change (∃ a : l.group, deckAction l.group a=δ) ↔ δ ∈ S.Γ
  constructor
  · rintro ⟨a,ha⟩
    rw [deckAction_eq_source] at ha
    exact ha ▸ (sourceDeckLiftEquiv S l a).property
  · intro hδ
    refine ⟨(sourceDeckLiftEquiv S l).symm ⟨δ,hδ⟩,?_⟩
    rw [deckAction_eq_source]
    simp only [MulEquiv.apply_symm_apply]

def axisToSL (S : QuotientSurface.{u}) (l : SL2Lift (sourceDeck S))
    (a : PrimitiveAxis S.Γ S.domain) : PrimitiveAxis (DeckGroup l.group) univ where
  deck := (MulEquiv.subgroupCongr (source_deck_image_eq S l)).symm a.deck
  axis := a.axis
  isometry := a.isometry
  period := a.period
  period_pos := a.period_pos
  translates := a.translates
  in_domain _ := mem_univ _
  primitive b m hm hb := by
    apply a.primitive (MulEquiv.subgroupCongr (source_deck_image_eq S l) b) m hm
    simpa only [map_pow,MulEquiv.apply_symm_apply] using
      congrArg (MulEquiv.subgroupCongr (source_deck_image_eq S l)) hb

def axisToSource (S : QuotientSurface.{u}) (hc : S.domain=univ) (l : SL2Lift (sourceDeck S))
    (a : PrimitiveAxis (DeckGroup l.group) univ) : PrimitiveAxis S.Γ S.domain where
  deck := MulEquiv.subgroupCongr (source_deck_image_eq S l) a.deck
  axis := a.axis
  isometry := a.isometry
  period := a.period
  period_pos := a.period_pos
  translates := a.translates
  in_domain _ := by rw [hc]; exact mem_univ _
  primitive b m hm hb := by
    apply a.primitive ((MulEquiv.subgroupCongr (source_deck_image_eq S l)).symm b) m hm
    simpa only [map_pow,MulEquiv.symm_apply_apply] using
      congrArg (MulEquiv.subgroupCongr (source_deck_image_eq S l)).symm hb

@[simp] theorem axisToSource_toSL (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (l : SL2Lift (sourceDeck S)) (a : PrimitiveAxis S.Γ S.domain) :
    axisToSource S hc l (axisToSL S l a)=a := by
  cases a
  simp only [axisToSL,axisToSource,MulEquiv.apply_symm_apply]

@[simp] theorem axisToSL_toSource (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (l : SL2Lift (sourceDeck S)) (a : PrimitiveAxis (DeckGroup l.group) univ) :
    axisToSL S l (axisToSource S hc l a)=a := by
  cases a
  simp only [axisToSL,axisToSource,MulEquiv.symm_apply_apply]

lemma conjugateOrInverse_map {Γ Δ : Subgroup DeckIsometry} (e : Γ ≃* Δ) (a b : Γ) :
    conjugateOrInverse (e a) (e b) ↔ conjugateOrInverse a b := by
  constructor
  · rintro ⟨c,hc | hc⟩
    · exact ⟨e.symm c,Or.inl (by simpa only [map_mul,map_inv,MulEquiv.symm_apply_apply] using congrArg e.symm hc)⟩
    · exact ⟨e.symm c,Or.inr (by simpa only [map_mul,map_inv,MulEquiv.symm_apply_apply] using congrArg e.symm hc)⟩
  · rintro ⟨c,hc | hc⟩
    · exact ⟨e c,Or.inl (by simpa only [map_mul,map_inv] using congrArg e hc)⟩
    · exact ⟨e c,Or.inr (by simpa only [map_mul,map_inv] using congrArg e hc)⟩

/-- Every original complete primitive is sent to its actual SL axial class. -/
def primitiveToSL (S : QuotientSurface.{u}) (C : PrimitiveGeometry.{u,v} S)
    (l : SL2Lift (sourceDeck S)) (γ : C.Primitive) : Classes.Primitive l.group :=
  Classes.classOf l.group (axisToSL S l (C.representative γ))

/-- The inverse uses the COMPLETE original source class map, not a selected
subcatalog or merely equal scalar length data. -/
def primitiveToSource (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) :
    Classes.Primitive l.group → C.Primitive :=
  Quotient.lift (fun a => C.classOf (axisToSource S hc l a)) (by
    intro a b hab
    apply (C.class_eq_iff _ _).mpr
    exact (conjugateOrInverse_map (MulEquiv.subgroupCongr (source_deck_image_eq S l)) a.deck b.deck).mpr hab)

/-- A genuine bijection of all original unoriented primitive closed geodesic
classes, with their actual positive-period axes and original projections. -/
def primitiveEquiv (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) :
    C.Primitive ≃ Classes.Primitive l.group where
  toFun := primitiveToSL S C l
  invFun := primitiveToSource S hc C l
  left_inv γ := by
    change C.classOf (axisToSource S hc l (axisToSL S l (C.representative γ)))=γ
    rw [axisToSource_toSL,C.class_representative]
  right_inv γ := by
    induction γ using Quotient.ind with
    | _ a =>
      change Classes.classOf l.group (axisToSL S l
        (C.representative (C.classOf (axisToSource S hc l a))))=Classes.classOf l.group a
      apply (Classes.class_eq_iff l.group _ _).mpr
      have h : conjugateOrInverse
          (C.representative (C.classOf (axisToSource S hc l a))).deck
          (axisToSource S hc l a).deck :=
        (C.class_eq_iff _ _).mp (C.class_representative _)
      have hh := (conjugateOrInverse_map
        (MulEquiv.subgroupCongr (source_deck_image_eq S l)).symm _ _).mpr h
      simpa only [primitiveToSource,Quotient.lift_mk,axisToSL,axisToSource,MulEquiv.symm_apply_apply] using hh

/-- The complete class bijection preserves the ORIGINAL physical lengths. -/
theorem primitiveEquiv_length (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (γ : C.Primitive) :
    let := source_lift_free S l
    Classes.length l.group (primitiveEquiv S hc C l γ)=C.length γ := by
  dsimp only
  let := source_lift_free S l
  exact Classes.length_classOf l.group (axisToSL S l (C.representative γ))

/-- The same bijection preserves the actual projected physical traces under
the same-source isometry, including both primitive orientations. -/
theorem primitiveEquiv_trace (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (γ : C.Primitive) :
    let := source_lift_discrete S l
    let := source_lift_free S l
    sourceIsometry S hc l '' Classes.trace l.group (primitiveEquiv S hc C l γ)=C.trace γ := by
  dsimp only
  let := source_lift_discrete S l
  let := source_lift_free S l
  change sourceIsometry S hc l '' Classes.trace l.group
    (Classes.classOf l.group (axisToSL S l (C.representative γ)))=C.trace γ
  rw [Classes.trace_classOf]
  exact sourceIsometry_trace S hc l (C.representative γ).axis

end WP.V5.Stage1.CoherentLift
