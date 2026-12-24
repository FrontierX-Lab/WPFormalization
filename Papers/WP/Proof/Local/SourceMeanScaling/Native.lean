import Papers.WP.Proof.Local.SourceRootLengthSupport.Terminal

/-! Literal scalar calculus on the existing actual full-support frame
observable and on the original cyclic frame sum. No new law is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.MeanScale
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WordLines
open WP.V5.Local.SupportFibreConjugacy WP.V5.Local.JointSupport
open WP.V5.Local.FixedTuple WP.V5.Local.CarrierIntegrability WP.V5.ActualSignedFibre

theorem rawTupleValue_mul (Gamma:SurfaceGroup)(R:ℝ)(j:ℕ)(c:ℝ≥0∞)
 (f:(Fin j→PSL2)→ℝ≥0∞)(x:PSL2):
 rawTupleValue Gamma R j (fun a=>c*f a) x=c*rawTupleValue Gamma R j f x:=by
 rw [rawTupleValue_eq_finite_sum,rawTupleValue_eq_finite_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro t _
 by_cases ht:(fun i=>(t.val i).val)∈rawTupleSet Gamma x j
 · simp only [Set.indicator_of_mem ht]
 · simp only [Set.indicator_of_notMem ht,mul_zero]

theorem quotientRawTupleValue_mul (Gamma:CoreGroup)(R:ℝ)(j:ℕ)(c:ℝ≥0∞)
 (f:(Fin j→PSL2)→ℝ≥0∞)(fr:FrameBundle Gamma.val):
 quotientRawTupleValue Gamma R j (fun a=>c*f a) fr=c*quotientRawTupleValue Gamma R j f fr:=by
 induction fr using Quotient.inductionOn with
 | h x=>exact rawTupleValue_mul Gamma.val R j c f x

theorem signedFrameValue_nonneg_mul (Gamma:CoreGroup)(R:ℝ)(j:ℕ)(c:ℝ)(hc:0≤c)
 (f:(Fin j→PSL2)→ℝ)(fr:FrameBundle Gamma.val):
 signedFrameValue Gamma R j (fun a=>c*f a) fr=c*signedFrameValue Gamma R j f fr:=by
 have hp:(fun a=>ENNReal.ofReal (c*f a))=fun a=>ENNReal.ofReal c*ENNReal.ofReal (f a):=by
  funext a;exact ENNReal.ofReal_mul hc
 have hn:(fun a=>ENNReal.ofReal (-(c*f a)))=fun a=>ENNReal.ofReal c*ENNReal.ofReal (-f a):=by
  funext a
  rw [show -(c*f a)=c*(-f a) by ring,ENNReal.ofReal_mul hc]
 unfold signedFrameValue
 rw [hp,hn,quotientRawTupleValue_mul,quotientRawTupleValue_mul]
 simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc]
 ring

theorem signedFibre_nonneg_mul (Gamma:CoreGroup)(R:ℝ)(j:ℕ)(c:ℝ)(hc:0≤c)
 (f:(Fin j→PSL2)→ℝ):
 signedFibre Gamma R j (fun a=>c*f a)=c*signedFibre Gamma R j f:=by
 unfold signedFibre
 simp_rw [signedFrameValue_nonneg_mul Gamma R j c hc f]
 exact integral_const_mul c _

/-- The ORIGINAL complete-frame cyclic sum is linear for every real scalar,
by its actual finite primitive-window tuple formula at each frame. -/
theorem signedQuotientTupleSum_mul (Gamma:SurfaceGroup)(R:ℝ)(j:ℕ)
 (S:Set (PrimitiveDeckTuple Gamma j))(hS:ConjugationInvariant Gamma j S)
 (c:ℝ)(f:(Fin j→PSL2)→ℝ)(fr:FrameBundle Gamma):
 signedQuotientTupleSum Gamma R j S hS (fun a=>c*f a) fr=
  c*signedQuotientTupleSum Gamma R j S hS f fr:=by
 induction fr using Quotient.inductionOn with
 | h x=>
  change signedQuotientTupleSum Gamma R j S hS (fun a=>c*f a) (frameProjection Gamma x)=
   c*signedQuotientTupleSum Gamma R j S hS f (frameProjection Gamma x)
  rw [signedQuotientTupleSum_projection,signedQuotientTupleSum_projection,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> simp

end WP.V5.MeanScale
