import Papers.WP.Proof.Local.SourceRootFunctional.Genera
import Papers.WP.Proof.Local.SourcePositiveOrthant.FullPatterns

/-! Actual SAME source I_f consumer of the complete signed coefficient
normalization. ONE source family is produced before ALL tests/lengths and
finite exterior genus choices. No root volume is divided or postulated. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.RootFunctional
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.Stage1.BoundaryGraph WP.Task2.CoefficientsWindows
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}

/-- The all-genus dimension normalization specializes to the ORIGINAL
source planar P^(-(a+k-3))*I, with its signed integer exponent. -/
theorem normalized_planar_source_eq (F:FibreFamily G)(a k:ℕ)(st:Stable 0 (a+k))
 (x:Fin k→ℝ)(hx:∀i,0<x i)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 normalizedFunctional 0 a k (sourceWPIntegral F 0 a k st x hx R hR j hj f)=
   sourceNormalizedPlanarIntegral F a k st x hx R hR j hj f:=by
 have hd:(dimension 0 (a+k):ℤ)=(a:ℤ)+(k:ℤ)-3:=by
   simpa only [Nat.cast_zero,mul_zero,zero_add,Nat.cast_add] using
     WP.V5.Stage1.GraphLabels.dimension_int 0 (a+k) st
 have hp:(2*Real.pi^2)^(dimension 0 (a+k))=(2*Real.pi^2)^((a:ℤ)+(k:ℤ)-3):=
   (zpow_natCast _ _).symm.trans (congrArg (fun e:ℤ=>(2*Real.pi^2)^e) hd)
 rw [normalizedFunctional,hp,sourceNormalizedPlanarIntegral,zpow_neg]
 ring

variable {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)

/-- ONE genuine source family yields the exact original P/coefficient
formula for its actual signed root WP integral. The complete finite genus
and cusp convolution is computed, no coefficient/bound/law field assumed.
The positive n condition belongs to Phi'_g's (n-1) extraction; W.7 itself
continues to include n=0 in the separately proved volume formula. -/
theorem exists_actual_root_coefficient_family:
 ∃F:FibreFamily G,
   (∀(a b:ℕ)(st:Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
     (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
     F a b st L hL R hR j hj f
       ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
       WP.V5.ActualSignedFibre.signedFibre
         (WP.V5.ActualCutFibres.representedCoreGroup
           (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
   ∀(g n h a k sigma b:ℕ)(A0:Finset (Fin b→ℕ))(deg:Fin b→ℕ)(L:∀i,Fin (deg i)→ℝ)
     (_hn:1≤n)(_hParent:Stable g n)(_ha:a≤n)(hRoot:Stable h (a+k))
     (_hEuler:∀gen∈A0,(∑i,(gen i:ℤ))+(h:ℤ)+(k:ℤ)-(sigma:ℤ)=(g:ℤ)+b)
     (_hSlots:(∑i,(deg i:ℤ))=(k:ℤ)-2*(sigma:ℤ))
     (x:Fin k→ℝ)(hx:∀i,0<x i)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j),
     labelledFunctionalGenusSum P G g n a A0 deg L
       (sourceWPIntegral F h a k hRoot x hx R hR j hj f)=
       ((n:ℝ)*(2*Real.pi^2)^((sigma:ℤ)-(k:ℤ))/(a.factorial:ℝ))*
         normalizedFunctional h a k (sourceWPIntegral F h a k hRoot x hx R hR j hj f)*
         (PowerSeries.coeff (n-a) (allocatedBoundarySeries P G deg L A0)/
           realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)):=by
 obtain ⟨F,hF,_hUnique⟩:=exists_unique_actual_fibre_family W0 S
 refine ⟨F,(fun a b st L hL R hR j hj f rho=>(hF.1 a b st L hL R hR j hj f rho).2.2),?_⟩
 intro g n h a k sigma b A0 deg L hn hParent ha hRoot hEuler hSlots x hx R hR j hj f
 exact actual_signed_genus_coefficient P G g n h a k sigma b A0 deg L _
   hn hParent ha hRoot hEuler hSlots

end WP.V5.RootFunctional
