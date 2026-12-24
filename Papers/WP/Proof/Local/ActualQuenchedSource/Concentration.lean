import Papers.WP.Proof.Local.NonannularSignedVariance.Centered
import Papers.WP.Proof.Local.NonannularConcentration.Source
import Papers.WP.Proof.Local.FrameHaar.Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped Classical BigOperators Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.ActualFullConcentration
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.TupleIntegral WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.FiniteMean WP.V5.Local.FactorialConcentration
open WP.V5.Local.ParabolicMean
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
  {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}


open WP.V5.Local.NonannularSigned
/-- Actual signed concentration, consuming the genuine two-root nonnegative source. -/
theorem actual_nonannular_signed_centered_l2 (SB:SourceBundle A hc)
    (W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
    (T:MulticurveTopology.{0,v,w,z} G H)
    (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))
    (hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
    (f:BorelWindowTest R j):
    (∀ᶠm:ℕ in atTop,MemLp
      (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
        originalNonannularStatistic SB (hs m) X R j f.val)
      2 (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
      (originalNonannularStatistic SB (hs m) X R j f.val-
        ∫Z:G.Moduli (gs m) (ns m) (fun _=>0),
          originalNonannularStatistic SB (hs m) Z R j f.val
          ∂wpProbability G (gs m) (ns m))^2
      ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)) := by
  apply actual_nonannular_signed_variance_of_nonnegative SB gs ns hs R hR j _ f
  intro q hq
  simpa only [originalNonannularStatistic, WP.V5.Local.ParabolicMean.physicalArea] using
    WP.V5.Stage1.NonannularConcentration.original_nonnegative_nonannular_centered_l2
      W0 S T WP.V5.Local.FrameHaar.fixedFrameHaarGeometry gs ns hs hg lam hlam hd
      R hR j hj q hq

/-- Actual signed concentration, consuming the genuine two-root nonnegative source. -/
theorem actual_nonannular_raw_centered_l2 (SB:SourceBundle A hc)
    (W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
    (T:MulticurveTopology.{0,v,w,z} G H)
    (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))
    (hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
    (f:WindowTuple R j→ℝ)(hf:Measurable f)(K:ℝ)(hK:0≤K)(hb:∀a,‖f a‖≤K):
    (∀ᶠm:ℕ in atTop,MemLp
      (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
        originalNonannularStatistic SB (hs m) X R j f)
      2 (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
      (originalNonannularStatistic SB (hs m) X R j f-
        ∫Z:G.Moduli (gs m) (ns m) (fun _=>0),
          originalNonannularStatistic SB (hs m) Z R j f
          ∂wpProbability G (gs m) (ns m))^2
      ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)) := by
  apply original_nonannular_raw_test_variance_of_nonnegative SB gs ns hs R hR j _ f hf K hK hb
  intro q hq
  simpa only [originalNonannularStatistic, WP.V5.Local.ParabolicMean.physicalArea] using
    WP.V5.Stage1.NonannularConcentration.original_nonnegative_nonannular_centered_l2
      W0 S T WP.V5.Local.FrameHaar.fixedFrameHaarGeometry gs ns hs hg lam hlam hd
      R hR j hj q hq

end WP.V5.Local.ActualFullConcentration
