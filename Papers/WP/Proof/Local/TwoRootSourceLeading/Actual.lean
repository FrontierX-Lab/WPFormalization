import Papers.WP.Proof.Local.TwoRootLeadingWeighted.WeightedSum
import Papers.WP.Proof.Local.TwoRootKernelLimit.Weighted
import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.CapWeights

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
namespace WP.V5.Stage1.PairSourceLeading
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
include hF in
/-- Every attachment uses the actual root source integral; Borel
regularity comes from its existing joint producer and the actual cap
series coefficients, not from an assumed model density field. -/
theorem measurable_actual_source_attachment (a k : ℕ) (st : WP.Stable 0 (a+k))
    (lam : ℝ) (hlam : 0<lam) (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : BorelWindowTest R j) (i : Fin k) :
    Measurable (fun L : PositiveLengths k=>ENNReal.ofReal (attachmentDensity P G lam a L i
      (sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f)))):=by
  have hJ:=WP.V5.RootRegularity.measurable_sourceWPIntegral W0 S0 F hF 0 a k st R hR j hj (positiveTest f)
  have hY : WP.densityY lam∈Icc (0 : ℝ) WP.y₀:=
    ⟨(WP.Analysis.densityY_spec lam hlam.le).1.1,(WP.Analysis.densityY_spec lam hlam.le).1.2.le⟩
  have hx : WP.XR (WP.densityY lam)∈Ico (0 : ℝ) WP.xCritical:=by
    have hh:=(WP.Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
    rw [show 2*(lam/2)=lam by ring] at hh
    exact ⟨hh.1.le,hh.2⟩
  have hb : Continuous (fun t : ℝ=>WP.boundaryFactor (WP.densityY lam) t):=by
    simpa only [Function.comp_def,id] using WP.boundaryFactor_joint_continuous.comp
      ((continuous_const : Continuous (fun _ : ℝ=>(⟨WP.densityY lam,hY⟩ : Icc (0 : ℝ) WP.y₀))).prodMk continuous_id)
  have he (s : Fin k) : Measurable (fun L : PositiveLengths k=>L.val s):=
    (measurable_pi_apply s).comp measurable_subtype_coe
  have hc (s : Fin k) : Measurable (fun L : PositiveLengths k=>
      (planarCapSeries P G (L.val s) (WP.XR (WP.densityY lam))).re):=by
    convert (WP.V5.Stage1.NonsimpleFunctional.cap_clipped_measurable P G _ hx).comp (he s) using 1
    funext L
    simp only [Function.comp_def,max_eq_left (L.property s).le]
  have hw : Measurable (fun L : PositiveLengths k=>attachmentCoefficient P G lam a L i):=by
    unfold attachmentCoefficient
    exact (measurable_const.mul (hb.measurable.comp (he i))).mul
      (Finset.measurable_fun_prod _ (fun s _=>hc s))
  exact ((hJ.div_const _).mul hw).ennreal_ofReal

/-- Actual zero-volume compatibility supplied directly by the same
finite root WP measure. This is not an added nonzero-volume condition. -/
theorem actual_source_attachment_zero_volume (a k : ℕ) (st : WP.Stable 0 (a+k))
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j)
    (L : PositiveLengths k)
    (hV : wpVolume G 0 (a+k) (carrierBoundaryLengths a L.val)=0) :
    sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f)=0:=
  actual_root_integral_zero_of_volume_zero F 0 a k st L.val L.property R hR j hj (positiveTest f) hV

include hF in
/-- The exhaustive attachment sum factorizes for the two actual rooted
WP integrals on the original marked carrier lengths. -/
theorem actual_source_leading_integrals_eq_product {k1 k2 : ℕ}
    (d : (x : LeadingIndex k1 k2)→Fin (Fintype.card (Vertex x.1.val)+1)→ℕ)
    (a0 a1 : ℕ)
    (hd0 : ∀x,d x (WP.V5.Stage1.TwoRootSkeleton.selectedRoots x.1.val 0)=a0)
    (hd1 : ∀x,d x (WP.V5.Stage1.TwoRootSkeleton.selectedRoots x.1.val 1)=a1)
    (st0 : WP.Stable 0 (a0+k1)) (st1 : WP.Stable 0 (a1+k2))
    (lam : ℝ) (hlam : 0<lam) (W R S : ℝ) (hR : 0≤R) (hS : 0≤S)
    (j k : ℕ) (hj : 0<j) (hk : 0<k) (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑x : LeadingIndex k1 k2,actualCandidateIntegral P G x (d x) a0 a1 lam W
      (fun L=>sourceWPIntegral F 0 a0 k1 st0 L.val L.property R hR j hj (positiveTest f))
      (fun L=>sourceWPIntegral F 0 a1 k2 st1 L.val L.property S hS k hk (positiveTest q)))=
    (∑i : Fin k1,∫⁻L : PositiveLengths k1,
      ENNReal.ofReal (attachmentDensity P G lam a0 L i
        (sourceWPIntegral F 0 a0 k1 st0 L.val L.property R hR j hj (positiveTest f)))*
        ∏s,ENNReal.ofReal (L.val s) ∂positiveLengthMeasure.restrict (physicalBox k1 W))*
    (∑i : Fin k2,∫⁻L : PositiveLengths k2,
      ENNReal.ofReal (attachmentDensity P G lam a1 L i
        (sourceWPIntegral F 0 a1 k2 st1 L.val L.property S hS k hk (positiveTest q)))*
        ∏s,ENNReal.ofReal (L.val s) ∂positiveLengthMeasure.restrict (physicalBox k2 W)):=by
  exact actual_leading_candidate_integrals_eq d a0 a1 hd0 hd1 st0 st1 lam hlam W _ _
    (actual_source_attachment_zero_volume F a0 k1 st0 R hR j hj f)
    (actual_source_attachment_zero_volume F a1 k2 st1 S hS k hk q)
    (measurable_actual_source_attachment W0 S0 F hF a0 k1 st0 lam hlam R hR j hj f)
    (measurable_actual_source_attachment W0 S0 F hF a1 k2 st1 lam hlam S hS k hk q)

include hF in
theorem actual_source_leading_integrals_le_product {k1 k2 : ℕ}
    (d : (x : LeadingIndex k1 k2)→Fin (Fintype.card (Vertex x.1.val)+1)→ℕ)
    (a0 a1 : ℕ)
    (hd0 : ∀x,d x (WP.V5.Stage1.TwoRootSkeleton.selectedRoots x.1.val 0)=a0)
    (hd1 : ∀x,d x (WP.V5.Stage1.TwoRootSkeleton.selectedRoots x.1.val 1)=a1)
    (st0 : WP.Stable 0 (a0+k1)) (st1 : WP.Stable 0 (a1+k2))
    (lam : ℝ) (hlam : 0<lam) (W R S : ℝ) (hR : 0≤R) (hS : 0≤S)
    (j k : ℕ) (hj : 0<j) (hk : 0<k) (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑x : LeadingIndex k1 k2,actualCandidateIntegral P G x (d x) a0 a1 lam W
      (fun L=>sourceWPIntegral F 0 a0 k1 st0 L.val L.property R hR j hj (positiveTest f))
      (fun L=>sourceWPIntegral F 0 a1 k2 st1 L.val L.property S hS k hk (positiveTest q)))≤
    (∑i : Fin k1,∫⁻L : PositiveLengths k1,
      ENNReal.ofReal (attachmentDensity P G lam a0 L i
        (sourceWPIntegral F 0 a0 k1 st0 L.val L.property R hR j hj (positiveTest f)))*
        ∏s,ENNReal.ofReal (L.val s) ∂positiveLengthMeasure.restrict (physicalBox k1 W))*
    (∑i : Fin k2,∫⁻L : PositiveLengths k2,
      ENNReal.ofReal (attachmentDensity P G lam a1 L i
        (sourceWPIntegral F 0 a1 k2 st1 L.val L.property S hS k hk (positiveTest q)))*
        ∏s,ENNReal.ofReal (L.val s) ∂positiveLengthMeasure.restrict (physicalBox k2 W)) :=
  (actual_source_leading_integrals_eq_product W0 S0 F hF d a0 a1 hd0 hd1 st0 st1
    lam hlam W R S hR hS j k hj hk f q).le

end WP.V5.Stage1.PairSourceLeading
