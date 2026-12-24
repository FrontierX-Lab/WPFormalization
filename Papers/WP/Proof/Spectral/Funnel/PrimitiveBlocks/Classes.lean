import Papers.WP.Proof.Spectral.Funnel.PrimitiveBlocks.Native

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.PrimitiveBlocks
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelPingPongProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped UpperHalfPlane MatrixGroups

/-- The actual SL element of the original chosen primitive axis. -/
def primitiveDeck (s:Waist) (a:Classes.Primitive (actualFunnelGroup s)) : actualFunnelGroup s :=
  let : IsCancelSMul (actualFunnelGroup s) ℍ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  (deckEquiv (actualFunnelGroup s)).symm (Classes.representative (actualFunnelGroup s) a).deck

lemma primitive_deck_eq (s:Waist) (a:Classes.Primitive (actualFunnelGroup s)) :
    let : IsCancelSMul (actualFunnelGroup s) ℍ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)
    deckEquiv (actualFunnelGroup s) (primitiveDeck s a)=
      (Classes.representative (actualFunnelGroup s) a).deck := by
  let : IsCancelSMul (actualFunnelGroup s) ℍ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  exact (deckEquiv (actualFunnelGroup s)).apply_symm_apply _

lemma primitive_deck_hyperbolic (s:Waist) (a:Classes.Primitive (actualFunnelGroup s)) :
    2 < |Matrix.trace (primitiveDeck s a).val.val| := by
  let : IsCancelSMul (actualFunnelGroup s) ℍ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  exact representedAxis_hyperbolic (actualFunnelGroup s)
    (Classes.representative (actualFunnelGroup s) a) (primitiveDeck s a) (primitive_deck_eq s a).symm

/-- A genuine chosen cyclic code for EVERY original primitive class. Its
existence is proved from actual group generation and actual hyperbolicity. -/
def primitiveBlockCode (s:Waist) (a:Classes.Primitive (actualFunnelGroup s)) : List Block :=
  Classical.choose (actual_hyperbolic_nonzero_blocks s (primitiveDeck s a) (primitive_deck_hyperbolic s a))

lemma primitive_code_spec (s:Waist) (a:Classes.Primitive (actualFunnelGroup s)) :
    primitiveBlockCode s a≠[] ∧
      (∀p∈primitiveBlockCode s a,p.1≠0 ∧ p.2≠0) ∧
      IsConj (primitiveDeck s a) (blockProduct (actualA s) (actualB s) (primitiveBlockCode s a)) :=
  Classical.choose_spec (actual_hyperbolic_nonzero_blocks s (primitiveDeck s a) (primitive_deck_hyperbolic s a))

/-- A section into codes is injective because equal codes imply actual
Gamma-conjugacy, hence equality in the ORIGINAL unoriented deck quotient.
No count bound or geometric class bijection is assumed as a field. -/
theorem primitive_block_code_injective (s:Waist) : Function.Injective (primitiveBlockCode s) := by
  let : IsCancelSMul (actualFunnelGroup s) ℍ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  intro a b hab
  have ha := (primitive_code_spec s a).2.2
  have hb := (primitive_code_spec s b).2.2
  rw [←hab] at hb
  have hc := ha.trans hb.symm
  obtain ⟨c,hc⟩ := isConj_iff.mp hc
  have hd := congrArg (deckEquiv (actualFunnelGroup s)) hc
  simp only [map_mul,map_inv,primitive_deck_eq] at hd
  have hrel : WP.External.HyperbolicPacking.conjugateOrInverse
      (Classes.representative (actualFunnelGroup s) a).deck
      (Classes.representative (actualFunnelGroup s) b).deck :=
    ⟨deckEquiv (actualFunnelGroup s) c,Or.inl hd.symm⟩
  calc
    a=Classes.classOf (actualFunnelGroup s) (Classes.representative (actualFunnelGroup s) a) :=
      (Classes.class_representative (actualFunnelGroup s) a).symm
    _=Classes.classOf (actualFunnelGroup s) (Classes.representative (actualFunnelGroup s) b) :=
      (Classes.class_eq_iff (actualFunnelGroup s) _ _).mpr hrel
    _=b := Classes.class_representative (actualFunnelGroup s) b

/-- Exact original period equals the displacement-infimum translation length
of the actual block matrix, not an arbitrary length attached to a code. -/
theorem primitive_code_length (s:Waist) (a:Classes.Primitive (actualFunnelGroup s)) :
    Classes.length (actualFunnelGroup s) a=
      hyperbolicTranslationLength (blockProduct
        (parabolicA (2*Real.cosh (s.val/4))) (parabolicB (2*Real.cosh (s.val/4)))
        (primitiveBlockCode s a)) := by
  let : IsCancelSMul (actualFunnelGroup s) ℍ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  have hperiod := representedAxis_period_eq (actualFunnelGroup s)
    (Classes.representative (actualFunnelGroup s) a) (primitiveDeck s a) (primitive_deck_eq s a).symm
  change Classes.length (actualFunnelGroup s) a=hyperbolicTranslationLength (primitiveDeck s a).val at hperiod
  rw [hperiod]
  obtain ⟨c,hc⟩ := isConj_iff.mp (primitive_code_spec s a).2.2
  have hm := map_block_product (actualFunnelGroup s).subtype (actualA s) (actualB s) (primitiveBlockCode s a)
  change (blockProduct (actualA s) (actualB s) (primitiveBlockCode s a)).val=
    blockProduct (parabolicA (2*Real.cosh (s.val/4))) (parabolicB (2*Real.cosh (s.val/4)))
      (primitiveBlockCode s a) at hm
  have hval := congrArg (fun v:actualFunnelGroup s=>v.val) hc
  change c.val*(primitiveDeck s a).val*c.val⁻¹=
    (blockProduct (actualA s) (actualB s) (primitiveBlockCode s a)).val at hval
  rw [←hm,←hval]
  exact (translationLength_conjugate (primitiveDeck s a).val c.val).symm

end WP.V5.Spectral.PrimitiveBlocks
