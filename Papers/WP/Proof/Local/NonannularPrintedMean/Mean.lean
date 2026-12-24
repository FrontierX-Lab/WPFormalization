import Papers.WP.Proof.Local.SourceMeanScaling.Functional
import Papers.WP.Proof.Local.ParabolicMean.Arithmetic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators Topology
namespace WP.V5.Stage1.NonannularPrintedMean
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

open WP.V5.MeanScale WP.V5.CompleteMean WP.V5.Local.ParabolicMean

include hF in
/-- The SAME supplied actual family F determines the full printed
nonannular first mean. Bounded tests need not be unit bounded. -/
theorem actual_nonannular_printed_mean_nscale_tendsto
    (T : MulticurveTopology.{0,v,w,z} G H)
    (gs ns : ℕ→ℕ) (hs : ∀m,WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j) :
    Tendsto (fun m=>(∫X : G.Moduli (gs m) (ns m) (fun _=>0),
      WP.V5.OuterSigned.sourceSigned (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
        (SB.regularity (gs m) (ns m) (hs m) X) R j (extendWindowTest f.val)
        ∂wpProbability G (gs m) (ns m))/(ns m : ℝ)) atTop
      (𝓝 (fullPrintedPlanarFormula F lam R hR j hj f)):=by
  obtain ⟨F0,hF0,hExact⟩:=WP.V5.RootFunctional.exists_original_probability_literal_W7 W0 S
  have heF : F=F0:=family_ext W0 S F F0 hF hF0
  subst F0
  obtain ⟨C,hC,hbound⟩:=f.property.2
  obtain ⟨q,hq,he⟩:=exists_unit_rescaling f C hC hbound
  have hPrinted : fullPrintedPlanarFormula F lam R hR j hj q=fixedFullFormula F lam R hR j hj q:=by
    rw [full_printed_planar_eq_boxed W0 S F hF,
      printed_planar_eq_finite W0 S F hF,
      fixed_full_formula_planar F lam hlam]
  have hu : Tendsto (fun m=>(∫X : G.Moduli (gs m) (ns m) (fun _=>0),
      WP.V5.OuterSigned.sourceSigned (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
        (SB.regularity (gs m) (ns m) (hs m) X) R j (extendWindowTest q.val)
        ∂wpProbability G (gs m) (ns m))/(ns m : ℝ)) atTop
      (𝓝 (fullPrintedPlanarFormula F lam R hR j hj q)):=by
    rw [hPrinted]
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    obtain ⟨N,hN⟩:=original_full_pattern_uniform W0 S F hF T R hR j hj
      gs ns hg lam hlam hd (eps/2) (by positivity)
    filter_upwards [eventually_ge_atTop N,hg.eventually_ge_atTop (WP.V5.NativeRootBudget.rootCap R j+3)]
      with m hm hgm
    have hLarge : WP.V5.NativeRootBudget.rootCap R j+2<gs m:=by omega
    rw [(hExact T (gs m) (ns m) (hs m) R hR j hj hLarge q).1,Real.dist_eq]
    exact (hN m hm q hq).trans_lt (by linarith)
  have hscale (m : ℕ) (X : G.Moduli (gs m) (ns m) (fun _=>0)) :
      WP.V5.OuterSigned.sourceSigned (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
        (SB.regularity (gs m) (ns m) (hs m) X) R j (extendWindowTest f.val)=
      (C+1)*WP.V5.OuterSigned.sourceSigned (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
        (SB.regularity (gs m) (ns m) (hs m) X) R j (extendWindowTest q.val):=by
    rw [he]
    unfold WP.V5.OuterSigned.sourceSigned
    rw [extend_scaleTest]
    simp_rw [signedQuotientTupleSum_mul]
    exact integral_const_mul _ _
  have hscaled:=hu.const_mul (C+1)
  rw [he,fullPrintedPlanarFormula_scale W0 S F hF]
  convert hscaled using 1
  funext m
  rw [←he]
  simp_rw [hscale]
  rw [integral_const_mul]
  ring


include hF in
/-- The actual physical-area normalization of the SAME printed
nonannular mean; only the proved deterministic n/area limit is applied. -/
theorem actual_nonannular_printed_mean_areascale_tendsto
    (T : MulticurveTopology.{0,v,w,z} G H)
    (gs ns : ℕ→ℕ) (hs : ∀m,WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j) :
    Tendsto (fun m=>∫X : G.Moduli (gs m) (ns m) (fun _=>0),
      WP.V5.OuterSigned.sourceSigned (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
        (SB.regularity (gs m) (ns m) (hs m) X) R j (extendWindowTest f.val)/
        (2*Real.pi*(2*(gs m : ℝ)-2+(ns m : ℝ)))
        ∂wpProbability G (gs m) (ns m)) atTop
      (𝓝 ((lam/(2*Real.pi*(2+lam)))*fullPrintedPlanarFormula F lam R hR j hj f)):=by
  have hmean:=actual_nonannular_printed_mean_nscale_tendsto W0 S F hF T
    gs ns hs hg lam hlam hd R hR j hj f
  have hcoef:=coefficient_tendsto_finite_density gs ns hs lam hlam.le hg hd
  have hprod:=hcoef.mul hmean
  have hn : ∀ᶠm in atTop,ns m≠0:=by
    filter_upwards [hd.eventually_const_le (show lam/2<lam by linarith)] with m hm
    intro hz
    simp only [hz,Nat.cast_zero,zero_div] at hm
    linarith
  apply Tendsto.congr' ?_ hprod
  filter_upwards [hn] with m hnm
  rw [integral_div]
  unfold cuspCoefficient physicalArea
  have hnR : (ns m : ℝ)≠0:=by exact_mod_cast hnm
  field_simp

end WP.V5.Stage1.NonannularPrintedMean
