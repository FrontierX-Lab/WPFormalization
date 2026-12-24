import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCutFrickeMask
import Papers.WP.Proof.Local.ActualNativeCutFibre.Effective

/-! The literal marked Fricke complement on the original finite cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set
open scoped Classical MatrixGroups UpperHalfPlane Pointwise ENNReal
universe u w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.BorderedSource WP.V5.Local.NativeCoreDeck WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {Q : CofiniteSurfaceGroup} {k : ℕ} (R : PeripheralSystem Q.val k)
  {Z : Set (Fin k)} (σ : Set (TotalModuli R Z))

/-- An exact equality of the physical deck-isometry groups suffices for
the full intrinsic screen on the corresponding native holonomy group. -/
theorem physicalOffIntrinsicFrickeScreen_of_deck
    (T : QuotientSurface.{w}) (Γ : SurfaceGroup)
    (hΓ : T.Γ = Γ.val.group.map pslToIsometryHom) :
    physicalOffIntrinsicFrickeScreen R σ T = if groupInIntrinsicFrickeScreen R Z σ Γ then 0 else 1 := by
  have h : (∃ (Λ : SurfaceGroup) (E : DeckIsometry),
      (Λ.val.group.map pslToIsometryHom).map (MulAut.conj E).toMonoidHom = T.Γ ∧
        groupInFrickeScreen R Z σ Λ) ↔ groupInIntrinsicFrickeScreen R Z σ Γ := by
    rw [hΓ,groupInIntrinsicFrickeScreen_iff_deck_orbit]
    constructor
    · rintro ⟨Λ,E,hE,hΛ⟩
      exact ⟨Λ,E⁻¹,isometricDeckConjugacy_symm (Γ:=Λ) (Δ:=Γ) (E:=E) hE,hΛ⟩
    · rintro ⟨Λ,E,hE,hΛ⟩
      exact ⟨Λ,E⁻¹,isometricDeckConjugacy_symm hE,hΛ⟩
  simp only [physicalOffIntrinsicFrickeScreen,h]

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (F : Finset (Classes.Primitive l.group)) (z : ℍ)
  (hf : OrbitSurface.area l.group univ ≠ ⊤)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (hz : z ∈ cutOpen l.group F)

/-- The physical quotient of the finite-cut factory carries precisely
the deck isometries of its inherited original cut group. -/
theorem finiteCutQuotientSurface_deck_eq_native :
    (finiteCutQuotientSurface l.group hf F hs hd z hz).Γ =
      (cutSurface Γ l F z).val.group.map pslToIsometryHom := by
  change DeckGroup (pieceGroup l.group F z) = _
  rw [← cutLift_group Γ l F z]
  ext E
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨(cutLift Γ l F z).equivalence a,((cutLift Γ l F z).equivalence a).property,?_⟩
    exact lifted_deck_isometry _ _ _
  · rintro ⟨q,hq,rfl⟩
    let h := cutLift Γ l F z
    let a := h.equivalence.symm (⟨q,hq⟩ : Deck (cutSurface Γ l F z))
    refine ⟨a,?_⟩
    rw [← lifted_deck_isometry _ h a]
    exact congrArg (fun b : Deck (cutSurface Γ l F z) => pslToIsometryHom b)
      (h.equivalence.apply_symm_apply ⟨q,hq⟩)

theorem physicalOffIntrinsicFrickeScreen_finiteCut :
    physicalOffIntrinsicFrickeScreen R σ (finiteCutQuotientSurface l.group hf F hs hd z hz) =
      if groupInIntrinsicFrickeScreen R Z σ (cutSurface Γ l F z) then 0 else 1 :=
  physicalOffIntrinsicFrickeScreen_of_deck R σ _ _
    (finiteCutQuotientSurface_deck_eq_native Γ l F z hf hs hd hz)

include hz in
omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
/-- Changing the lift of the core point conjugates the inherited
effective PSL group by the same original ambient deck element. -/
theorem actual_cutSurface_translated_group (d : l.group) :
    (cutSurface Γ l F z).val.group.map
      (MulAut.conj (l.equivalence d : PSL2)).toMonoidHom =
        (cutSurface Γ l F (d • z)).val.group := by
  have hComp : cutComponent l.group F (d • z) = d • cutComponent l.group F z := by
    rw [←image_cutComponent l.group F d z hz,Set.image_smul]
  have hStab : pieceStabilizer l.group F (d • z) =
      (pieceStabilizer l.group F z).map (MulAut.conj d).toMonoidHom := by
    unfold pieceStabilizer
    rw [hComp,MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  let p : l.group →* PSL2 := Γ.val.group.subtype.comp l.equivalence.toMonoidHom
  have hRead (w : ℍ) : (cutSurface Γ l F w).val.group =
      (pieceStabilizer l.group F w).map p := by
    change ((pieceStabilizer l.group F w).map l.equivalence.toMonoidHom).map
      Γ.val.group.subtype = _
    rw [Subgroup.map_map]
  rw [hRead,hRead,hStab,Subgroup.map_map,Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro a
  change p d * p a * (p d)⁻¹ = p (d * a * d⁻¹)
  simp only [map_mul,map_inv]

include hz in
omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
/-- Lift points over the same actual ambient component produce conjugate
cut holonomy groups, with the inherited ambient lift providing the frame. -/
theorem actual_cutSurface_conjugate_of_same_projected_component
    (w : ℍ) (hMeet : OrbitSurface.projection l.group z ∈ ambientComponentImage l.group F w) :
    ∃ q : PSL2, (cutSurface Γ l F z).val.group.map (MulAut.conj q).toMonoidHom =
      (cutSurface Γ l F w).val.group := by
  obtain ⟨u,hu,huProj⟩ := hMeet
  obtain ⟨d,hdz⟩ := (OrbitSurface.projection_eq_iff l.group z u).mp huProj.symm
  have hComp : cutComponent l.group F (d • z) = cutComponent l.group F w := by
    rw [hdz]
    exact (cutComponent_eq_of_mem l.group F w u hu).symm
  refine ⟨l.equivalence d, (actual_cutSurface_translated_group Γ l F z hz d).trans ?_⟩
  unfold cutSurface cutStabilizer pieceStabilizer
  rw [hComp]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
