import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowFromAxes
import Papers.WP.Proof.Local.CoreMarking.Geometry

/-! Original ambient windows carry intrinsic unoriented marked words.
A fixed ambient marking gives the injective ordered word readout, and
physical lengths descend to these same classes. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.Local.WordMinimum
open WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.V5.Local.CoreMarking (physicalLength_conjugate physicalLength_inv)
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording

/-- The native unoriented words are transported by the actual deck
isomorphism, using its induced quotient equivalence. -/
def transportedReferenceWordEquiv {Γ Λ : SurfaceGroup} (f : Deck Γ ≃* Deck Λ) :
    ReferenceWordClass Γ ≃ ReferenceWordClass Λ where
  toFun := Quotient.map f (fun _ _ h => pslConjugateOrInverse_map f h)
  invFun := Quotient.map f.symm (fun _ _ h => pslConjugateOrInverse_map f.symm h)
  left_inv x := Quotient.inductionOn x (fun d => by
    change referenceWordClass (f.symm (f d)) = referenceWordClass d
    rw [f.symm_apply_apply])
  right_inv x := Quotient.inductionOn x (fun d => by
    change referenceWordClass (f (f.symm d)) = referenceWordClass d
    rw [f.apply_symm_apply])

/-- Physical length of an original marked unoriented word in the given
actual marked representation. -/
def originalMarkedWordLength {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    (ρ : FN.MarkedRepresentation P) : ReferenceWordClass R.val → ℝ :=
  Quotient.lift (fun d => physicalLength (ρ.val.hom d)) (by
    intro d e h
    obtain ⟨b,hb | hb⟩ := h
    · rw [hb,map_mul,map_mul,map_inv,physicalLength_conjugate]
    · rw [hb,map_mul,map_mul,map_inv,map_inv,physicalLength_conjugate,physicalLength_inv])

/-- Changing from the actual labelled PSL axis to the canonical native
representative retains its original unoriented deck word. -/
theorem original_referenceWordClass_native_axis (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [IsCancelSMul l.group ℍ] (a : PSLAxis Γ) :
    referenceWordClass (nativeReferencePSLAxis Γ l (Classes.classOf l.group (nativePrimitiveAxis Γ l a))).deck =
      referenceWordClass a.deck := by
  let p := nativePrimitiveAxis Γ l a
  let q := Classes.representative l.group (Classes.classOf l.group p)
  let T := (deckEquiv l.group).symm.trans l.equivalence
  have hp : T p.deck = a.deck := by
    change l.equivalence ((deckEquiv l.group).symm ((deckEquiv l.group) (l.equivalence.symm a.deck))) = _
    rw [(deckEquiv l.group).symm_apply_apply,l.equivalence.apply_symm_apply]
  have hq : T q.deck = (nativeReferencePSLAxis Γ l (Classes.classOf l.group p)).deck := rfl
  have hClass : Classes.classOf l.group q = Classes.classOf l.group p := Classes.class_representative l.group _
  obtain ⟨d,hd | hd⟩ := (Classes.class_eq_iff l.group q p).mp hClass
  · exact (referenceWordClass_eq_iff _ _).mpr ⟨T d,Or.inl (by
      simpa only [map_mul,map_inv,hp,hq] using congrArg T hd)⟩
  · exact (referenceWordClass_eq_iff _ _).mpr ⟨T d,Or.inr (by
      simpa only [map_mul,map_inv,hp,hq] using congrArg T hd)⟩

universe u v
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (hReg : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
  {Γ : SurfaceGroup} (f : Deck Γ ≃* Deck (sourceGroup B.surface hReg)) {r : ℕ} {W : ℝ}

/-- Read each original ordered window as a reference word using the
specified common actual ambient marking for the whole fibre. -/
def originalAmbientWindowReferenceWords (ω : Window B r W) : Fin r → ReferenceWordClass Γ := by
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  exact fun i => (transportedReferenceWordEquiv f).symm (referenceWordClass
    (nativeReferencePSLAxis (sourceGroup B.surface hReg) l (nativeTuple B hc l ω i)).deck)

/-- The original ambient labelled windows remain distinct after reading
ordered words in the same reference deck. -/
theorem originalAmbientWindowReferenceWords_injective :
    Function.Injective (originalAmbientWindowReferenceWords B hc hReg l f (r := r) (W := W)) := by
  intro a b h
  apply original_ambient_window_word_injective B hc hReg l
  funext i
  exact (transportedReferenceWordEquiv f).symm.injective (congrFun h i)

end WP.V5.GenuineChildCut
