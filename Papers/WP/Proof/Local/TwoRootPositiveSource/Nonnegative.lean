import Papers.WP.Proof.Local.TwoRootPositiveKernel.Coordinate
import Papers.WP.Proof.Local.TwoRootSourceWeights.Source

/-! Nonnegative tests on the literal signed full-support fibre. This is
proved from its actual positive/negative frame integrals, not from its mean. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PositivePairSource
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.SupportFibreConjugacy WP.V5.ActualSignedFibre
open WP.V5.Local.JointSupport WP.V5.Local.WordLines WP.V5.GenuineChildCut
open WP.V5.Local.FN
open WP.V5.ActualSupportFunctor WP.V5.RawFibre WP.V5.Stage1.PairSigned

/-- Pointwise positivity on the SAME actual full-support frame statistic.
No size, first-moment or concentration result is a premise. -/
theorem actual_signedFibre_nonneg (Gamma : CoreGroup) (R : ℝ) (j : ℕ)
    (f : (Fin j→PSL2)→ℝ) (hf : ∀a,0≤f a) : 0 ≤ signedFibre Gamma R j f:=by
  have hminus : (fun a=>ENNReal.ofReal (-f a))=(fun _=>0):=by
    funext a
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (hf a))
  have hz (fr : FrameBundle Gamma.val) :
      quotientRawTupleValue Gamma R j (fun _=>0) fr=0:=by
    induction fr using Quotient.inductionOn with
    | h x=>
      change rawTupleValue Gamma.val R j (fun _=>0) x=0
      simp [rawTupleValue,Set.indicator_apply]
  unfold signedFibre
  apply integral_nonneg
  intro fr
  unfold signedFrameValue
  rw [hminus,hz,ENNReal.toReal_zero,sub_zero]
  exact ENNReal.toReal_nonneg

/-- Positivity descends to the ORIGINAL marked-representation quotient. -/
theorem actual_signedModuliFibre_nonneg {Q : CofiniteSurfaceGroup} {n : ℕ}
    (per : PeripheralSystem Q.val n) (L : Fin n→ℝ) (R : ℝ) (j : ℕ)
    (f : (Fin j→PSL2)→ℝ) (hf : ∀a,0≤f a) (X : Moduli per L) :
    0 ≤ signedModuliFibre per L R j f X:=by
  refine Quot.inductionOn X ?_
  intro rho
  exact actual_signedFibre_nonneg _ R j f hf

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)

/-- A positive-part coordinate is nonnegative at EVERY actual child WP
point; no unproved nonnegative family is introduced. -/
theorem actual_signedCoordinate_positive_nonneg {n r : ℕ} (D : MulticurveCutData n r)
    (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (c : Fin D.components)
    (x : WP.V5.GenuineChildCut.PositiveLengths r) (R : ℝ) (j : ℕ)
    (f : BorelWindowTest R j)
    (Y : G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)) :
    0 ≤ signedCoordinate W0 S0 D st R j (positiveTest f).val x c Y:=by
  unfold signedCoordinate sameGSignedFibre
  apply actual_signedModuliFibre_nonneg
  intro a
  rw [extend_positiveTest]
  exact le_max_right _ _

end WP.V5.Stage1.PositivePairSource
