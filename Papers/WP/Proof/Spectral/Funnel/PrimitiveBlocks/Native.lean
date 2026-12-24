import Papers.WP.Proof.Spectral.Funnel.PrimitiveBlocks.Generation
import Papers.WP.Proof.Spectral.Funnel.PrimitiveBlocks.Shortest
import Papers.WP.Proof.Spectral.Targets.HeckeModelIntensity
import Papers.WP.Proof.Spectral.Funnel.Word.FunnelIntegerPowers
import Papers.WP.Proof.Spectral.Funnel.PingPong.SourceFunnelGroup
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveClasses

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.PrimitiveBlocks
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelWordProof WP.V5.Spectral.FunnelPingPongProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped UpperHalfPlane MatrixGroups

/-- The two actual generators as elements of the SAME original SL subgroup. -/
def actualA (s:Waist) : actualFunnelGroup s :=
  ⟨parabolicA (2*Real.cosh (s.val/4)),Subgroup.subset_closure (by left;rfl)⟩
def actualB (s:Waist) : actualFunnelGroup s :=
  ⟨parabolicB (2*Real.cosh (s.val/4)),Subgroup.subset_closure (by right;rfl)⟩

/-- Every actual element obtains a finite code from its original closure
membership. No arbitrary presentation or geometric counting premise. -/
theorem actual_element_code (s:Waist) (g:actualFunnelGroup s) :
    ∃xs:List Block,blockProduct (actualA s) (actualB s) xs=g := by
  obtain ⟨xs,hxs⟩ := code_exists_of_mem_closure
    (parabolicA (2*Real.cosh (s.val/4))) (parabolicB (2*Real.cosh (s.val/4))) g.val g.property
  refine ⟨xs,Subtype.ext ?_⟩
  have hm := map_block_product (actualFunnelGroup s).subtype (actualA s) (actualB s) xs
  exact hm.trans hxs

lemma actual_hyperbolic_no_peripheral (s:Waist) (g:actualFunnelGroup s)
    (hg:2 < |Matrix.trace g.val.val|) :
    NoPeripheralPower (actualA s) (actualB s) g := by
  intro m
  constructor
  · intro hc
    obtain ⟨c,hc⟩ := isConj_iff.mp hc
    have ht:=congrArg (fun v:actualFunnelGroup s=>Matrix.trace v.val.val) hc
    change Matrix.trace (c.val*g.val*c.val⁻¹).val=
      Matrix.trace ((parabolicA (2*Real.cosh (s.val/4)))^m).val at ht
    rw [trace_conjugate,parabolicA_zpow] at ht
    have hp:Matrix.trace (parabolicA ((m:ℝ)*(2*Real.cosh (s.val/4)))).val=2 := by
      norm_num [parabolicA,Matrix.trace_fin_two]
    rw [hp] at ht
    rw [ht] at hg
    norm_num at hg
  · intro hc
    obtain ⟨c,hc⟩ := isConj_iff.mp hc
    have ht:=congrArg (fun v:actualFunnelGroup s=>Matrix.trace v.val.val) hc
    change Matrix.trace (c.val*g.val*c.val⁻¹).val=
      Matrix.trace ((parabolicB (2*Real.cosh (s.val/4)))^m).val at ht
    rw [trace_conjugate,parabolicB_zpow] at ht
    have hp:Matrix.trace (parabolicB ((m:ℝ)*(2*Real.cosh (s.val/4)))).val=2 := by
      norm_num [parabolicB,Matrix.trace_fin_two]
    rw [hp] at ht
    rw [ht] at hg
    norm_num at hg

/-- Genuine ALL actual hyperbolic elements have cyclic representatives with
positive block count and EVERY integer power nonzero. -/
theorem actual_hyperbolic_nonzero_blocks (s:Waist) (g:actualFunnelGroup s)
    (hg:2 < |Matrix.trace g.val.val|) :
    ∃xs:List Block,xs≠[] ∧ (∀p∈xs,p.1≠0 ∧ p.2≠0) ∧
      IsConj g (blockProduct (actualA s) (actualB s) xs) := by
  apply exists_nonzero_cyclic_blocks _ _ _ (actual_hyperbolic_no_peripheral s g hg)
  obtain ⟨xs,hxs⟩ := actual_element_code s g
  exact ⟨xs,by rw [hxs];exact IsConj.refl g⟩

end WP.V5.Spectral.PrimitiveBlocks
