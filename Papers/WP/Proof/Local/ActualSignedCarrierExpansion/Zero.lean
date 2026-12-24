import Papers.WP.Proof.Local.ActualSignedCarrierExpansion.Absolute
import Papers.WP.Proof.Local.SignedWPIntegrability.Parts

/-! The signed no-box implication is proved from its ACTUAL absolute NN
fibre, not from a default Bochner zero or an added own cutoff premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.SignedRecords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WordLines
open WP.V5.BoundedCodes WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.ActualSignedFibre
open WP.V5.Stage1.CoherentLift WP.V5.SignedWP WP.V5.WindowRecords
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

/-- A zero ACTUAL absolute integral yields actual integrability and zero
signed value. This intermediate analytic condition is discharged below. -/
theorem signed_zero_of_absolute_zero (Gamma:CoreGroup) (R:ℝ) (j:ℕ)
    (f:(Fin j→PSL2)→ℝ) (hf:Measurable f)
    (ha:actualFibre R j (fun a=>ENNReal.ofReal |f a|) Gamma=0) :
    Integrable (signedFrameValue Gamma R j f) (frameMeasure Gamma.val) ∧
      signedFibre Gamma R j f=0 := by
  have hp:=actual_signed_parts Gamma R j f hf (ha ▸ (by simp:(0:ℝ≥0∞)≠⊤))
  have hmono (g:(Fin j→PSL2)→ℝ≥0∞) (hg:Measurable g)
      (hga:∀a,g a≤ENNReal.ofReal |f a|) : actualFibre R j g Gamma≤actualFibre R j (fun a=>ENNReal.ofReal |f a|) Gamma := by
    calc
      _= _ := actualFibre_eq_frame Gamma R j g hg
      _≤ _ := lintegral_mono (quotientRawTupleValue_mono Gamma R j _ _ hga)
      _= _ := (actualFibre_eq_frame Gamma R j _ hf.abs.ennreal_ofReal).symm
  have hpos:actualFibre R j (fun a=>ENNReal.ofReal (f a)) Gamma=0:=
    le_antisymm ((hmono _ hf.ennreal_ofReal (fun a=>ENNReal.ofReal_le_ofReal (le_abs_self (f a)))).trans_eq ha) bot_le
  have hneg:actualFibre R j (fun a=>ENNReal.ofReal (-f a)) Gamma=0:=
    le_antisymm ((hmono _ hf.neg.ennreal_ofReal (fun a=>ENNReal.ofReal_le_ofReal (neg_le_abs (f a)))).trans_eq ha) bot_le
  refine ⟨hp.2.2.1,?_⟩
  rw [hp.2.2.2,hpos,hneg]
  simp

variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
  (q:StarRecord B hc l beta) (SP:SupportingPieceClassics B hc)
  (R:ℝ) (hR:0≤R) (j:ℕ) (f:(Fin j→PSL2)→ℝ) (hf:Measurable f)

include SP hR hf in
theorem signed_record_zero_without_shortness
    (hshort:¬q.catalogue⊆B.curves.short (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))) :
    Integrable (signedFrameValue (starGroup B hc l beta h q) R j f)
      (frameMeasure (starGroup B hc l beta h q).val) ∧
      signedFibre (starGroup B hc l beta h q) R j f=0 := by
  have ha:actualFibre R j (fun a=>ENNReal.ofReal |f a|) (starGroup B hc l beta h q)=0:=by
    by_contra hn
    exact hshort (contributing_record_short B hc h l beta q SP R hR j
      (fun a=>ENNReal.ofReal |f a|) hf.abs.ennreal_ofReal hn)
  exact signed_zero_of_absolute_zero _ R j f hf ha

include SP hR hf in
/-- Exact no-box signed edge r! identity. The whole SAME-group signed
observable is used; lack of shortness implies integrability and true zero. -/
theorem universal_signed_record_edge_factorial :
    (∑'s:RecordWindows B hc l beta q (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
      signedFibre (actualComponentCoreGroup B hc h l
        (WP.V5.Stage1.TrueCutRecording.nativeTuple B hc l s.val)
        (WP.V5.Stage1.TrueCutRecording.nativeTuple_injective B hc l s.val)
        (WP.V5.Stage1.TrueCutRecording.nativeTuple_simple B hc l s.val)
        (WP.V5.Stage1.TrueCutRecording.nativeTuple_disjoint B hc l s.val) beta
        (windowRootOverRecord B hc l beta q s.val s.property)) R j f)=
      (q.catalogue.card.factorial:ℝ)*signedFibre (starGroup B hc l beta h q) R j f := by
  by_cases hshort:q.catalogue⊆B.curves.short (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))
  · exact actual_record_signed_edge_factorial B hc h l beta q _ hshort R j f
  · have hz:=(signed_record_zero_without_shortness B hc h l beta q SP R hR j f hf hshort).2
    simp_rw [actual_window_signed_over_record,hz]
    simp

end WP.V5.SignedRecords
