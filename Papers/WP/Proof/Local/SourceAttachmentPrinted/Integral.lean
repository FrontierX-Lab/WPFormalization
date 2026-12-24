import Papers.WP.Proof.Local.SourceAttachmentPrinted.Scalar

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
include hF in
/-- The attachment sum integrates to the literal original printed planar
root density with exactly ONE external 1/k!. Full physical positive boxes
and the original independent slot Jacobian are retained. -/
theorem actual_source_attachment_integrals_for_measure (a k : ℕ) (st : WP.Stable 0 (a+k))
    (lam : ℝ) (hlam : 0<lam) (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : BorelWindowTest R j) (mu : Measure (PositiveLengths k)) :
    let D:=fun L : PositiveLengths k=>
      (sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f)/(2*Real.pi^2)^(a+k-3))*
      ((WP.XR (WP.densityY lam))^((a : ℤ)-1)*(2*Real.pi^2)^(-(k : ℤ))/(a.factorial : ℝ))*
      (∑i : Fin k,WP.boundaryFactor (WP.densityY lam) (L.val i)*
        ∏s∈Finset.univ.erase i,(planarCapSeries P G (L.val s) (WP.XR (WP.densityY lam))).re)
    (∑i : Fin k,∫⁻L : PositiveLengths k,
      ENNReal.ofReal (attachmentDensity P G lam a L i
        (sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f)))*
        ∏s,ENNReal.ofReal (L.val s) ∂mu)=
    ENNReal.ofReal ((k.factorial : ℝ)⁻¹)*
      (∫⁻L : PositiveLengths k,ENNReal.ofReal (D L)*∏s,ENNReal.ofReal (L.val s)
        ∂mu):=by
  intro D
  have he (L : PositiveLengths k) :
      (∑i : Fin k,ENNReal.ofReal (attachmentDensity P G lam a L i
        (sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f))))=
      ENNReal.ofReal ((k.factorial : ℝ)⁻¹)*ENNReal.ofReal (D L):=by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>actual_source_attachment_nonneg W0 S0 F hF
      a k st lam hlam R hR j hj f L i)]
    rw [actual_attachment_sum_normalization F a k st lam R hR j hj f L]
    exact ENNReal.ofReal_mul (by positivity)
  have hm (i : Fin k) : Measurable (fun L : PositiveLengths k=>
      ENNReal.ofReal (attachmentDensity P G lam a L i
        (sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f)))*
        ∏s,ENNReal.ofReal (L.val s)):=
    (measurable_actual_source_attachment W0 S0 F hF a k st lam hlam R hR j hj f i).mul
      (Finset.measurable_prod _ (fun s _=>((measurable_pi_apply s).comp measurable_subtype_coe).ennreal_ofReal))
  calc
    _=(∫⁻L : PositiveLengths k,
      ∑i : Fin k,ENNReal.ofReal (attachmentDensity P G lam a L i
        (sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f)))*
        ∏s,ENNReal.ofReal (L.val s) ∂mu):=
      (lintegral_finsetSum Finset.univ (fun i _=>hm i)).symm
    _=(∫⁻L : PositiveLengths k,ENNReal.ofReal ((k.factorial : ℝ)⁻¹)*
      (ENNReal.ofReal (D L)*∏s,ENNReal.ofReal (L.val s))
        ∂mu):=by
      apply lintegral_congr_ae
      filter_upwards [] with L
      rw [←Finset.sum_mul,he]
      exact mul_assoc _ _ _
    _=_:=lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end WP.V5.Stage1.AttachmentPrinted
