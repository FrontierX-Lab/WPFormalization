import Papers.WP.Proof.Spectral.Funnel.PrimitiveBlocks.Classes

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.PrimitiveBlocks
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped UpperHalfPlane MatrixGroups

abbrev CyclicCodes := Σq:ℕ,(Fin q→ℤ)×(Fin q→ℤ)
def codeM (xs:List Block) (i:Fin xs.length) : ℤ := (xs[i]).1
def codeN (xs:List Block) (i:Fin xs.length) : ℤ := (xs[i]).2

def primitiveSigmaCode (s:Waist) (a:Classes.Primitive (actualFunnelGroup s)) : CyclicCodes :=
  let xs:=primitiveBlockCode s a
  ⟨xs.length,codeM xs,codeN xs⟩

def codeList (c:CyclicCodes) : List Block := List.ofFn (fun i=>(c.2.1 i,c.2.2 i))

lemma code_list_primitive_sigma (s:Waist) (a:Classes.Primitive (actualFunnelGroup s)) :
    codeList (primitiveSigmaCode s a)=primitiveBlockCode s a := by
  change List.ofFn (fun i:Fin (primitiveBlockCode s a).length=>
    ((primitiveBlockCode s a)[i].1,(primitiveBlockCode s a)[i].2))=primitiveBlockCode s a
  exact List.ofFn_getElem

/-- Injection of the genuine ORIGINAL unoriented primitive quotient into
ALL positive-count finite alternating integral-power words. -/
theorem primitive_sigma_code_injective (s:Waist) : Function.Injective (primitiveSigmaCode s) := by
  intro a b hab
  apply primitive_block_code_injective s
  have h:=congrArg codeList hab
  simpa only [code_list_primitive_sigma] using h

lemma primitive_sigma_code_spec (s:Waist) (a:Classes.Primitive (actualFunnelGroup s)) :
    1≤(primitiveSigmaCode s a).1 ∧
      (∀i,(primitiveSigmaCode s a).2.1 i≠0) ∧
      (∀i,(primitiveSigmaCode s a).2.2 i≠0) := by
  have hs:=primitive_code_spec s a
  refine ⟨?_,?_,?_⟩
  · change 1≤(primitiveBlockCode s a).length
    exact List.length_pos_iff.mpr hs.1
  · intro i
    exact (hs.2.1 ((primitiveBlockCode s a)[i]) (List.getElem_mem _)).1
  · intro i
    exact (hs.2.1 ((primitiveBlockCode s a)[i]) (List.getElem_mem _)).2

lemma block_product_alternating (s:ℝ) (xs:List Block) :
    blockProduct (parabolicA (2*Real.cosh (s/4))) (parabolicB (2*Real.cosh (s/4))) xs=
      alternatingWord s (codeM xs) (codeN xs) := by
  unfold blockProduct alternatingWord
  congr 1
  exact (List.ofFn_getElem_eq_map xs (blockElement (parabolicA (2*Real.cosh (s/4)))
    (parabolicB (2*Real.cosh (s/4))))).symm

/-- Exact physical length dictionary for the actual chosen finite code. -/
theorem primitive_sigma_code_length (s:Waist) (a:Classes.Primitive (actualFunnelGroup s)) :
    Classes.length (actualFunnelGroup s) a=
      hyperbolicTranslationLength (alternatingWord s.val
        (primitiveSigmaCode s a).2.1 (primitiveSigmaCode s a).2.2) := by
  rw [primitive_code_length,block_product_alternating]
  rfl

end WP.V5.Spectral.PrimitiveBlocks
