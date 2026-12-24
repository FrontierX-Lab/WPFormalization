import Papers.WP.Proof.Local.NonannularConcentration.Printed
import Papers.WP.Proof.Local.NonannularPairPartition.Moment
import Papers.WP.Proof.Local.NonannularPrintedMean.Mean
import Papers.WP.Proof.Local.NonannularVariance.NNMoment
import Papers.WP.Proof.Local.ParabolicMean.Source

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators Topology
namespace WP.V5.Stage1.NonannularConcentration
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.NativeRootBudget
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutComponentFamily WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.RawFibre WP.V5.SignedCutIntegral WP.V5.ActualCutFibres WP.V5.ActualSignedFibre
open WP.V5.Local.TupleIntegral WP.V5.Local.CutSlot WP.V5.BoundaryRelabelProposal.Actual
open WP.V5.CoefficientsVolume WP.V5.CoefficientsVolume.Continuation WP.Task2.CoefficientsWindows
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hcA:CompleteAmbient A}
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
  (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
  (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
  F g n st L hL R hR j hj f
   ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
    signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
      R j (extendWindowTest f.val))

open WP.V5.ExcessTypes WP.V5.PlanarLimit WP.V5.RootRegularity WP.V5.OuterAssembly WP.V5.CutEdgeReindex

open WP.V5.RootLength WP.V5.ExcessTypes WP.V5.PlanarLimit WP.V5.GenuineChildCut
open WP.V5.OuterAssembly WP.V5.AnnularMean WP.V5.Stage1.AnnularBound
open WP.V5.RootLength

open WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.AttachmentPrinted
open WP.V5.Stage1.PairGlobalUpper WP.V5.Stage1.GlobalPairWP
open WP.V5.Stage1.NonannularPairPartition WP.V5.Stage1.NonannularPrintedMean
open WP.V5.Stage1.NonannularVariance WP.V5.Local.ParabolicMean WP.V5.OuterSigned

include hF in
/-- Genuine actual positive-test concentration: the disjoint coefficient
one bound and the actual O(1/g) overlap are consumed, rather than assumed. -/
theorem actual_nonnegative_nonannular_concentration
    (T : MulticurveTopology.{0,v,w,z} G H) (FH : FixedFrameHaarGeometry)
    (gs ns : ℕ→ℕ) (hs : ∀m,WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j)
    (hfpos : ∀a,0≤f.val a) :
    (∀ᶠm in atTop,MemLp (fun X : G.Moduli (gs m) (ns m) (fun _=>0)=>
      sourceSigned (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
        (SB.regularity (gs m) (ns m) (hs m) X) R j (extendWindowTest f.val)/
        (2*Real.pi*(2*(gs m : ℝ)-2+(ns m : ℝ)))) 2 (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m=>∫X : G.Moduli (gs m) (ns m) (fun _=>0),
      ((sourceSigned (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
          (SB.regularity (gs m) (ns m) (hs m) X) R j (extendWindowTest f.val)/
          (2*Real.pi*(2*(gs m : ℝ)-2+(ns m : ℝ))))-
        ∫Y : G.Moduli (gs m) (ns m) (fun _=>0),
          sourceSigned (A.model (gs m) (ns m) Y) (hcA (gs m) (ns m) Y)
            (SB.regularity (gs m) (ns m) (hs m) Y) R j (extendWindowTest f.val)/
            (2*Real.pi*(2*(gs m : ℝ)-2+(ns m : ℝ)))
          ∂wpProbability G (gs m) (ns m))^2 ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0 : ℝ)):=by
  let mu (m : ℕ):=wpProbability G (gs m) (ns m)
  let v (m : ℕ):=fun X : G.Moduli (gs m) (ns m) (fun _=>0)=>
    sourceSigned (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
      (SB.regularity (gs m) (ns m) (hs m) X) R j (extendWindowTest f.val)/
      (2*Real.pi*(2*(gs m : ℝ)-2+(ns m : ℝ)))
  let (m : ℕ) : IsProbabilityMeasure (mu m):=source_wp_probability (G:=G) (gs m) (ns m) (hs m)
  have hMem : ∀ᶠm in atTop,MemLp (v m) 2 (mu m):=by
    filter_upwards [hg.eventually_ge_atTop 3] with m hm
    exact actual_nonnegative_nonannular_memLp_two A hcA SB W0 S T
      (gs m) (ns m) hm (hs m) R hR j hj f hfpos
  refine ⟨hMem,?_⟩
  let Q:=lam/(2*Real.pi*(2+lam))
  let L:=fullPrintedPlanarFormula F lam R hR j hj f
  have hmean : Tendsto (fun m=>∫X,v m X ∂mu m) atTop (𝓝 (Q*L)):=
    actual_nonannular_printed_mean_areascale_tendsto W0 S F hF T
      gs ns hs hg lam hlam hd R hR j hj f
  apply centered_square_tendsto_zero_of_nn_second_moment mu v (Q*L) hMem hmean
  have hpositive : positiveTest f=f:=by
    apply Subtype.ext
    funext a
    exact max_eq_left (hfpos a)
  let pair (m : ℕ):=ENNReal.ofReal ((cuspVolume G (gs m) (ns m)*(ns m : ℝ)^2)⁻¹)*
    (∫⁻X,originalDisjointPairSum (SB:=SB) A hcA (hs m) R R j j
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a)) X
      ∂G.wpMeasure (gs m) (ns m) (fun _=>0))
  have hLpos : 0≤fullPrintedPlanarFormula F lam R hR j hj (positiveTest f):=by
    unfold fullPrintedPlanarFormula
    apply tsum_nonneg
    intro k
    apply mul_nonneg (by positivity)
    apply tsum_nonneg
    intro a
    split_ifs with st
    · exact WP.V5.PrintedPlanarNN.actual_full_type_nonneg W0 S F hF a k st lam hlam R hR j hj f
    · exact le_rfl
  have hL : 0≤L:=by simpa only [hpositive] using hLpos
  have hPair : ∀eps : ℝ,0<eps→∀ᶠm in atTop,pair m≤ENNReal.ofReal (L^2)+ENNReal.ofReal eps:=by
    have hp:=actual_disjoint_pair_printed_upper W0 S F hF T R R hR hR j j hj hj
      f f gs ns hs hg lam hlam hd
    have hn : ∀ᶠm in atTop,0<ns m:=by
      filter_upwards [hd.eventually_const_le (show lam/2<lam by linarith)] with m hm
      by_contra hh
      have hz : ns m=0:=by omega
      simp only [hz,Nat.cast_zero,zero_div] at hm
      linarith
    intro eps heps
    filter_upwards [hp eps heps,hn] with m hm hnm
    have hnR : (0 : ℝ)<ns m:=by exact_mod_cast hnm
    have hden : 0<cuspVolume G (gs m) (ns m)*(ns m : ℝ)^2:=
      mul_pos (actual_cusp_volume_positive P G (gs m) (ns m) (hs m) hnm) (pow_pos hnR 2)
    simp only [hpositive] at hm
    rw [←pow_two,←ENNReal.ofReal_pow hL] at hm
    simpa only [pair,L,ENNReal.ofReal_inv_of_pos hden] using hm
  obtain ⟨Ctest,hCtest,hb⟩:=f.property.2
  obtain ⟨C,N0,hC,hN,hMoment⟩:=actual_positive_nonannular_second_moment_upper
    A hcA SB W0 S T FH R hR j hj (lam/2) (2*lam) (by positivity) (by linarith)
  have hDensity : ∀ᶠm in atTop,(ns m : ℝ)/(gs m : ℝ)∈Icc (lam/2) (2*lam):=
    (hd.eventually_const_le (by linarith)).and (hd.eventually_le_const (by linarith))
  have hdom : ∀ᶠm in atTop,(∫⁻X,ENNReal.ofReal ((v m X)^2) ∂mu m)≤
      ENNReal.ofReal ((cuspCoefficient (gs m) (ns m))^2)*pair m+
        ENNReal.ofReal (C*Ctest^2/(gs m : ℝ)):=by
    filter_upwards [hg.eventually_ge_atTop N0,hDensity] with m hm hdM
    exact hMoment (gs m) (ns m) (hs m) hm hdM f hfpos Ctest hCtest hb
  have hq : Tendsto (fun m=>cuspCoefficient (gs m) (ns m)) atTop (𝓝 Q):=
    coefficient_tendsto_finite_density gs ns hs lam hlam.le hg hd
  have he : Tendsto (fun m=>C*Ctest^2/(gs m : ℝ)) atTop (𝓝 (0 : ℝ)):=by
    have hinv : Tendsto (fun m=>(gs m : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)):=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hg)
    simpa only [mul_zero,div_eq_mul_inv] using hinv.const_mul (C*Ctest^2)
  exact scaled_nn_second_moment_upper _ pair _ _ L Q hq he hdom hPair

end WP.V5.Stage1.NonannularConcentration
