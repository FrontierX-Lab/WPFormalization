import Papers.WP.Proof.Local.OuterSignedCarrierWP.Signed

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.FiniteMean
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Stage1.CoherentLift

/-- One actual primitive-window cap precedes every source, order and unit
Borel test. The physical source area, not a cut-cover coarea, is used. -/
theorem sourceSigned_uniform_unit_bound (R:ℝ)(hR:0≤R):
 ∃M:ℕ,∀(B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(h:DeckRegularity B.surface)
 (_l:SL2Lift (sourceDeck B.surface))(j:ℕ)(f:WindowTuple R j→ℝ),Measurable f→
 (∀t,|f t|≤1)→|WP.V5.OuterSigned.sourceSigned B hc h R j (extendWindowTest f)|≤
  (M:ℝ)^j*(B.surface.area univ).toReal:=by
 obtain ⟨M,hM⟩:=WP.V5.OuterSigned.sourceNN_uniform_bound.{u,v} R hR
 refine ⟨M,?_⟩
 intro B hc h l j f hf hb
 have hbe:∀a,|extendWindowTest f a|≤1:=by
  intro a
  simpa only [Real.norm_eq_abs] using extendWindowTest_bound f 1 zero_le_one
   (fun t=>by simpa only [Real.norm_eq_abs] using hb t) a
 have hp:=hM B hc h l j (fun a=>ENNReal.ofReal (extendWindowTest f a)) 1
  (fun a=>by exact (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hbe a))).trans_eq (by norm_num))
 have hn:=hM B hc h l j (fun a=>ENNReal.ofReal (-extendWindowTest f a)) 1
  (fun a=>by exact (ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hbe a))).trans_eq (by norm_num))
 have htop:(M:ℝ≥0∞)^j*1*B.surface.area univ≠⊤:=by
  exact ENNReal.mul_ne_top (by simp) B.surface.finite_area
 have hpr:=ENNReal.toReal_mono htop hp
 have hnr:=ENNReal.toReal_mono htop hn
 simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,mul_one] at hpr hnr
 have he:=(WP.V5.OuterSigned.sourceSigned_parts B hc h l R hR j (extendWindowTest f)
  (measurable_extendWindowTest f hf) 1 hbe).2
 rw [he]
 have hp0:=ENNReal.toReal_nonneg (a:=WP.V5.OuterSigned.sourceNN B hc h R j (fun a=>ENNReal.ofReal (extendWindowTest f a)))
 have hn0:=ENNReal.toReal_nonneg (a:=WP.V5.OuterSigned.sourceNN B hc h R j (fun a=>ENNReal.ofReal (-extendWindowTest f a)))
 exact abs_le.mpr ⟨by linarith,by linarith⟩

end WP.V5.FiniteMean
