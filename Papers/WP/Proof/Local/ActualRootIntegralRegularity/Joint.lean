import Papers.WP.Proof.Local.RawRootedFibre.Integrals
import Papers.WP.Proof.Local.GenuineCutModuli.Objects
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! The actual signed WP root kernel through ALL classes and EVERY original
complete Euler genus/cusp allocation. No numeric-volume model replaces I_f. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.RootRegularity
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.Spectral
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val))


/-- Fixed literal cusp-zero face for the original cusp-first physical vector. -/
def cuspFace (a k:ℕ):Set (Fin (a+k)) := {i|i.val<a}

def carrierFace (a:ℕ){k:ℕ}(x:PositiveLengths k):LengthFace (a+k) (cuspFace a k):=by
 refine ⟨carrierBoundaryLengths a x.val,?_⟩
 intro i
 refine Fin.addCases (fun q=>?_) (fun q=>?_) i
 · simp only [cuspFace,Set.mem_ofPred_eq,Fin.val_castAdd,q.isLt,true_implies,
     carrierBoundaryLengths,Fin.append_left]
   exact ⟨trivial,fun hn=>(hn trivial).elim⟩
 · have hn:¬a+q.val<a:=by omega
   simp only [cuspFace,Set.mem_ofPred_eq,Fin.val_natAdd,hn,false_implies,true_and,
     carrierBoundaryLengths,Fin.append_right]
   exact fun _=>x.property q

theorem measurable_carrierFace (a k:ℕ):Measurable (carrierFace a (k:=k)):=by
 apply Measurable.subtype_mk
 apply Measurable.of_eval
 intro i
 refine Fin.addCases (fun q=>?_) (fun q=>?_) i
 · simpa only [carrierBoundaryLengths,Fin.append_left] using
     (measurable_const:Measurable (fun _:PositiveLengths k=>(0:ℝ)))
 · simpa only [carrierBoundaryLengths,Fin.append_right,Function.comp_def] using
     ((measurable_pi_apply q).comp (measurable_subtype_coe:Measurable (Subtype.val:PositiveLengths k→_)))

include hF in
/-- The original SAME-G signed WP root integral is genuinely Borel in its
positive physical vector, including repeated slots after measurable
precomposition. No choice of a varying representative is asserted Borel. -/
theorem measurable_sourceWPIntegral (h a k:ℕ)(st:WP.Stable h (a+k))
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 Measurable (fun x:PositiveLengths k=>
   sourceWPIntegral F h a k st x.val x.property R hR j hj f):=by
 obtain ⟨q,hq,hSlice⟩:=joint_source_fibre W0 S F hF h (a+k) st (cuspFace a k) R hR j hj f
 let J:=S.joint h (a+k) st (cuspFace a k)
 have hm:Measurable (fun x:PositiveLengths k=>∫t,q t ∂J.kernel (carrierFace a x)):=
   (hq.stronglyMeasurable.integral_kernel.measurable).comp (measurable_carrierFace a k)
 convert hm using 1
 funext x
 unfold sourceWPIntegral
 rw [←((S.typeSource h (a+k) st).measure_preserving
   (carrierBoundaryLengths a x.val) (carrier_lengths_nonnegative a x.val x.property)).integral_comp']
 rw [JointBorderedTypeSource.kernel_at]
 rw [integral_map_of_stronglyMeasurable (measurable_moduliSlice _ _) hq.stronglyMeasurable]
 apply integral_congr_ae
 exact Filter.Eventually.of_forall (hSlice (carrierFace a x))

end WP.V5.RootRegularity
