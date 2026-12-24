import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Joint
import Papers.WP.Proof.Local.OriginalExteriorCoefficientReindex.Source
import Papers.WP.Proof.Coefficients.V5CoefficientsVolumeContinuation.BoundaryMajorant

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
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.SourceSlotRealization WP.Critical WP.V5.Stage1.RootedClasses WP.V5.SourceLabels WP.V5.GlobalAllocation
open WP.V5.Spectral WP.V5.GenuineChildCut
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



open WP.Task2.CoefficientsWindows WP.V5.CoefficientsVolume WP.V5.CoefficientsVolume.Continuation WP.V5.NativeRootBudget

/-- Positivity follows from the SAME-G actual cusp volume and geometric
boundary polynomial comparison, not from a new source or root weight field. -/
theorem actual_root_volume_positive (h a k:ℕ)(st:WP.Stable h (a+k))(hk:0<k)
 (x:Fin k→ℝ)(hx:∀i,0<x i):
 0<wpVolume G h (a+k) (carrierBoundaryLengths a x):=by
 have hn:1≤a+k:=by omega
 have hp:=actual_cusp_volume_positive P G h (a+k) st hn
 have hl:1≤wpVolume G h (a+k) (carrierBoundaryLengths a x)/cuspVolume G h (a+k):=
   (geometric_boundary_majorant_nonempty P G h (a+k) st hn
     (carrierBoundaryLengths a x) (carrier_lengths_nonnegative a x hx)).1
 exact hp.trans_le (by simpa only [one_mul] using (le_div_iff₀ hp).mp hl)

/-- The literal SAME-G root volume is Borel in its physical length vector;
this is the already proved actual finite volume polynomial, not a source field. -/
theorem measurable_root_volume (h a k:ℕ)(st:WP.Stable h (a+k)):
 Measurable (fun x:PositiveLengths k=>wpVolume G h (a+k) (carrierBoundaryLengths a x.val)):=by
 have hp:Measurable (fun L:Fin (a+k)→ℝ=>WP.boundaryVolumeModel P h (a+k) L):=by
   unfold WP.boundaryVolumeModel
   fun_prop
 have hL:Measurable (fun x:PositiveLengths k=>carrierBoundaryLengths a x.val):=by
   have hm:=(measurable_carrierFace a k).subtype_coe
   exact hm
 have hM:Measurable (fun x:PositiveLengths k=>
   WP.boundaryVolumeModel P h (a+k) (carrierBoundaryLengths a x.val)):=by
   simpa only [Function.comp_def] using hp.comp hL
 convert hM using 1
 funext x
 exact WP.Geometry.wpVolume_eq_boundaryVolumeModel P G h (a+k) _ st
   (carrier_lengths_nonnegative a x.val x.property)

include hF in
/-- Actual I_f/V_root is Borel on positive physical vectors. The same
computed fibre family is used in numerator and SAME-G WP denominator. -/
theorem measurable_root_ratio (h a k:ℕ)(st:WP.Stable h (a+k))
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 Measurable (fun x:PositiveLengths k=>
   sourceWPIntegral F h a k st x.val x.property R hR j hj f/
     wpVolume G h (a+k) (carrierBoundaryLengths a x.val)):=
 (measurable_sourceWPIntegral W0 S F hF h a k st R hR j hj f).div
   (measurable_root_volume h a k st)

include hF in
/-- The actual root I/V ratio is uniformly bounded before ALL original
topologies/physical vectors/tests, on the genuine root complexity and
physical box. The normalization never substitutes an abstract root model. -/
theorem bounded_root_integral_volume_ratio
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j):
 ∃C0:ℝ,0≤C0 ∧∀(h a k:ℕ)(st:WP.Stable h (a+k)),0<k→
   2*h+a+k≤rootCap R j+2→∀(x:Fin k→ℝ)(hx:∀i,0<x i),
   (∀i,x i≤4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))→
   ∀(f:BorelWindowTest R j)(C:ℝ),0≤C→(∀t,|f.val t|≤C)→
   |sourceWPIntegral F h a k st x hx R hR j hj f/
       wpVolume G h (a+k) (carrierBoundaryLengths a x)|≤C0*C:=by
 obtain ⟨M,hM⟩:=WP.V5.ExteriorSeries.actual_root_integral_uniform_bound W0 S F hF R hR
 let N:=rootCap R j+2
 let W:=4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
 let B0:=2*Real.pi*(N:ℝ)+(N:ℝ)*W*Real.sinh (R/2)
 have hW:0≤W:=by dsimp [W];positivity
 have hSinh:0≤Real.sinh (R/2):=Real.sinh_nonneg_iff.mpr (by positivity)
 have hB0:0≤B0:=by dsimp [B0];positivity
 refine ⟨(M:ℝ)^j*B0,mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hB0,?_⟩
 intro h a k st hk hBudget x hx hxW f C hC hfC
 have hkN:k≤N:=by dsimp [N];omega
 have hp:0<wpVolume G h (a+k) (carrierBoundaryLengths a x):=
   actual_root_volume_positive h a k st hk x hx
 have hPerim:(∑i:Fin k,x i)≤(N:ℝ)*W:=by
   calc
    _≤∑_i:Fin k,W:=Finset.sum_le_sum (fun i _=>hxW i)
    _=(k:ℝ)*W:=by simp [nsmul_eq_mul]
    _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hkN) hW
 have hNat:2*h+(a+k)≤N:=by dsimp [N];omega
 have hReal:2*(h:ℝ)+((a+k:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast hNat
 have hArea:2*Real.pi*(2*(h:ℝ)+((a+k:ℕ):ℝ)-2)≤2*Real.pi*(N:ℝ):=
   mul_le_mul_of_nonneg_left (by linarith) (by positivity)
 have hB:2*Real.pi*(2*(h:ℝ)+((a+k:ℕ):ℝ)-2)+(∑i,x i)*Real.sinh (R/2)≤B0:=
   add_le_add hArea (mul_le_mul_of_nonneg_right hPerim hSinh)
 have hI:|sourceWPIntegral F h a k st x hx R hR j hj f|≤
   (M:ℝ)^j*C*B0*wpVolume G h (a+k) (carrierBoundaryLengths a x):=
   (hM h a k st x hx j hj f C hC hfC).2.trans
     (mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_left hB (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hC)) hp.le)
 rw [abs_div,abs_of_pos hp]
 apply (div_le_iff₀ hp).mpr
 convert hI using 1; ring

end WP.V5.RootRegularity
