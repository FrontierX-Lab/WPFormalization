import Papers.WP.Proof.Local.TwoRootSourceLeading.Actual

/-! Actual original catalogue bound at fixed two root-degrees. It uses
ONE true cut classification/index normalization, not a coarse orbit count. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.AttachmentPrinted
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.JointPositiveKernel
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀(g n : ℕ)(st : WP.Stable g n)(L : Fin n→ℝ)(hL : ∀i,0≤L i)
    (R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j)(f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

open WP.V5.Stage1.PairFunctional WP.V5.Spectral WP.V5.GenuineChildCut
open WP.V5.Stage1.PairSourceWeight WP.V5.CutEdgeReindex WP.V5.Stage1.PairKernelUpper
open WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.TwoRootLeading WP.V5.Stage1.PairKernelFold
open WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PairSourceLeading WP.V5.Stage1.PositivePairSource
/-- EXACT n-scale source density normalization. The RHS is the literal
body of original PlanarLimit.planarRootDensity, with its own 1/k! outside;
no density definition is copied or replaced. -/
theorem actual_attachment_sum_normalization (a k : ℕ) (st : WP.Stable 0 (a+k))
    (lam R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : BorelWindowTest R j) (L : PositiveLengths k) :
    (∑i : Fin k,attachmentDensity P G lam a L i
      (sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f)))=
    (k.factorial : ℝ)⁻¹*
      ((sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f)/
        (2*Real.pi^2)^(a+k-3))*
       ((WP.XR (WP.densityY lam))^((a : ℤ)-1)*(2*Real.pi^2)^(-(k : ℤ))/(a.factorial : ℝ))*
       (∑i : Fin k,WP.boundaryFactor (WP.densityY lam) (L.val i)*
         ∏s∈Finset.univ.erase i,(planarCapSeries P G (L.val s) (WP.XR (WP.densityY lam))).re)):=by
  let A:=sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f)/(2*Real.pi^2)^(a+k-3)
  let B:=(WP.XR (WP.densityY lam))^((a : ℤ)-1)*(2*Real.pi^2)^(-(k : ℤ))/(a.factorial : ℝ)
  let U:=fun i : Fin k=>WP.boundaryFactor (WP.densityY lam) (L.val i)*
    ∏s∈Finset.univ.erase i,(planarCapSeries P G (L.val s) (WP.XR (WP.densityY lam))).re
  have he (i : Fin k) : attachmentDensity P G lam a L i
      (sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f))=
      (k.factorial : ℝ)⁻¹*(A*B)*U i:=by
    dsimp only [attachmentDensity,attachmentCoefficient,WP.dimension,Nat.mul_zero,Nat.zero_add,A,B,U]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring_nf
  simp only [he,←Finset.mul_sum,mul_assoc,A,B,U]

include hF in
/-- Positivity is from the SAME actual positive-part source integral,
not from an unsigned replacement of the signed test. -/
theorem actual_source_attachment_nonneg (a k : ℕ) (st : WP.Stable 0 (a+k))
    (lam : ℝ) (hlam : 0<lam) (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : BorelWindowTest R j) (L : PositiveLengths k) (i : Fin k) :
    0≤attachmentDensity P G lam a L i
      (sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f)):=by
  unfold attachmentDensity
  exact mul_nonneg (div_nonneg (actual_sourceWPIntegral_positive_nonneg W0 S0 F hF
    0 a k st L.val L.property R hR j hj f) (by positivity))
      (attachmentCoefficient_nonneg lam hlam a L i)

end WP.V5.Stage1.AttachmentPrinted
