import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferenceWindow
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeReferenceAxes
import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceTupleOrbit

/-! The raw PSL simple ordered cut in a literal original ambient model
has a unique original recorded window with precisely its native classes. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

universe u v

/-- Every actual ordered PSL cut of the source surface is realized by
its same original complete primitive classes and exact physical window. -/
theorem original_ambient_window_existsUnique_from_axes
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (hReg : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
    {r : ℕ} (a : Fin r → PSLAxis (sourceGroup B.surface hReg))
    (ha : IsSimpleCut (sourceGroup B.surface hReg) a) {W : ℝ} (hW : ∀ i, (a i).period ≤ W) :
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    ∃! ω : Window B r W, nativeTuple B hc l ω = prescribedNativeTuple (sourceGroup B.surface hReg) l a := by
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  let Γ := sourceGroup B.surface hReg
  let C := primitiveEquiv B.surface hc B.curves l
  let κ := prescribedNativeTuple Γ l a
  let γ (i : Fin r) := C.symm (κ i)
  have hγ (i : Fin r) : C (γ i) = κ i := C.apply_symm_apply (κ i)
  obtain ⟨hi,hs,hd⟩ := prescribedNativeTuple_simple_disjoint Γ l a ha
  have hLength (i : Fin r) : B.curves.length (γ i) = (a i).period := by
    rw [← primitiveEquiv_length B.surface hc B.curves l (γ i),hγ]
    exact prescribedNativeTuple_length Γ l a i
  have hSimple (i : Fin r) : WP.External.ShortFillingGeometry.SimpleTrace B (γ i) := by
    apply (WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_simpleTrace_iff B hc l (γ i)).mpr
    rw [hγ]
    exact hs i
  have hDisjoint (i j : Fin r) (hij : i ≠ j) :
      Disjoint (B.curves.trace (γ i)) (B.curves.trace (γ j)) := by
    apply (WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_disjoint_iff B.surface hc B.curves l (γ i) (γ j)).mp
    rw [hγ,hγ]
    exact hd i j hij
  let ω : Window B r W := ⟨γ,⟨C.symm.injective.comp hi,hSimple,hDisjoint,fun i => (hLength i).trans_le (hW i)⟩⟩
  refine ⟨ω,funext hγ,fun ξ hξ => ?_⟩
  apply Subtype.ext
  funext i
  exact C.injective ((congrFun hξ i).trans (hγ i).symm)

/-- The original recorded windows have injective ordered native primitive
word data in their own actual complete ambient deck group. -/
theorem original_ambient_window_word_injective
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (hReg : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
    {r : ℕ} {W : ℝ} :
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    Function.Injective (fun (ω : Window B r W) (i : Fin r) => referenceWordClass
      (nativeReferencePSLAxis (sourceGroup B.surface hReg) l (nativeTuple B hc l ω i)).deck) := by
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  dsimp only
  intro a b he
  apply Subtype.ext
  funext i
  apply (primitiveEquiv B.surface hc B.curves l).injective
  let Δ := l.group
  let E : DeckGroup Δ ≃* Deck (sourceGroup B.surface hReg) := (deckEquiv Δ).symm.trans l.equivalence
  let c := Classes.representative Δ (nativeTuple B hc l a i)
  let d := Classes.representative Δ (nativeTuple B hc l b i)
  have hW := (referenceWordClass_eq_iff _ _).mp (congrFun he i)
  change @pslConjugateOrInverse (sourceGroup B.surface hReg) (E c.deck) (E d.deck) at hW
  change nativeTuple B hc l a i = nativeTuple B hc l b i
  rw [← Classes.class_representative Δ (nativeTuple B hc l a i),
    ← Classes.class_representative Δ (nativeTuple B hc l b i)]
  apply (Classes.class_eq_iff Δ c d).mpr
  obtain ⟨u,hu | hu⟩ := hW
  · refine ⟨E.symm u,Or.inl ?_⟩
    apply E.injective
    simpa only [map_mul,map_inv,E.apply_symm_apply] using hu
  · refine ⟨E.symm u,Or.inr ?_⟩
    apply E.injective
    simpa only [map_mul,map_inv,E.apply_symm_apply] using hu

end WP.V5.GenuineChildCut
