import Papers.WP.Proof.Local.ActualAnnularSimpleMean.Weight
import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Uniform.Scaled

/-! Literal U_{j,L}(f) inserted into the COMPLETE normal simple-curve mean,
uniformly over ALL original bounded Borel WindowTuple tests. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w z
open Set Filter MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal Topology
namespace WP.V5.AnnularMean
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral
open WP.V5.Stage1.AnnularBound WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.PositivePlanar
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (H:HyperbolicCurveGeometry.{u,v,w} G)(T:MulticurveTopology.{u,v,w,z} G H)
 (MI:MirzakhaniIntegration G H T)

include T MI in
/-- SAME primitive cyclic frame fibre, full physical periods and all matrix
tests. No smoothness, desired expectation or unproved Borel premise occurs.
The normal H catalogue-to-actual ambient source bridge is separate. -/
theorem annular_simple_mean_uniform
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j):
 ∀ε:ℝ,0<ε→∃N:ℕ,∀m≥N,∀f:WindowTuple R j→ℝ,Measurable f→
   (∀a,|f a|≤1)→
   |(∫X:G.Moduli (gs m) (ns m) (fun _=>0),simpleSum H X R (annularWeight R j f)
       ∂wpProbability G (gs m) (ns m))/(gs m:ℝ)-
     (∫t in Icc 0 R,annularWeight R j f t*t*positivePlanarDensity P G lam t)|≤ε:=by
 obtain ⟨K,hK,hWeights⟩:=all_order_uniform_annular_weights R
 intro ε hε
 obtain ⟨N,hN⟩:=WP.V5.SimpleUniform.all_simple_first_mean_uniform_bound H T MI gs ns hg
   lam hlam hd R hR K hK ε hε
 refine ⟨N,?_⟩
 intro m hm f hf hb
 obtain ⟨hw,_hp,hBound⟩:=hWeights j hj f hf hb
 exact hN m hm (annularWeight R j f) hw (fun t _=>hBound t)

end WP.V5.AnnularMean
