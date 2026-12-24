import Papers.WP.Proof.Local.ActualStarCutoff.Unboxed

/-! Pure signed integral transport from a genuine AE support theorem and
an independently proved restricted integrability statement. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal Classical
namespace WP.V5.SourceUnbox
open WP.V5.GenuineChildCut

theorem signed_integral_unbox {r:ℕ}(W:ℝ)(K:PositiveLengths r→ℝ)
 (hK:∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,
   (∃e:Fin r,W<x.val e)→K x=0)
 (hi:Integrable K ((positiveLengthMeasure (r:=r)).restrict {x|∀e,x.val e≤W})):
 Integrable K positiveLengthMeasure ∧
 (∫x:PositiveLengths r,K x ∂positiveLengthMeasure)=
   (∫x:PositiveLengths r in {x|∀e,x.val e≤W},K x ∂positiveLengthMeasure):=by
 let box:Set (PositiveLengths r):={x|∀e,x.val e≤W}
 have hbox:MeasurableSet box:=by
   have he:box=⋂e:Fin r,{x:PositiveLengths r|x.val e≤W}:=by ext x;simp [box]
   rw [he]
   exact MeasurableSet.iInter (fun e=>measurableSet_le
     ((measurable_pi_apply e).comp measurable_subtype_coe) measurable_const)
 have he:K=ᵐ[positiveLengthMeasure] box.indicator K:=by
   filter_upwards [hK] with x hx
   by_cases hb:x∈box
   · exact (Set.indicator_of_mem hb K).symm
   · rw [Set.indicator_of_notMem hb]
     apply hx
     have hn:¬∀e,x.val e≤W:=hb
     obtain ⟨e,he⟩:=not_forall.mp hn
     exact ⟨e,lt_of_not_ge he⟩
 have hI:Integrable (box.indicator K) positiveLengthMeasure:=
   (integrable_indicator_iff hbox).mpr hi
 exact ⟨hI.congr he.symm,(integral_congr_ae he).trans (integral_indicator hbox)⟩

end WP.V5.SourceUnbox
