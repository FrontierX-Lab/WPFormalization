import Papers.WP.Proof.Geometry.PlanarFirstMoment.Mean
import Papers.WP.Proof.RandomGeometry.GeneralPlanarOneStarUpper
import Papers.WP.Proof.RandomGeometry.GeneralPlanarDensityWeights

/-! The source ALL-type, ALL-physical-length one-waist estimate. Its mean
is derived from the literal actual MI count, never assumed in a source field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.SupercriticalPlanarScore
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SinglePlanar
open scoped ENNReal _root_.Topology
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    (H:HyperbolicCurveGeometry.{u,v,w} G)(T:MulticurveTopology.{u,v,w,z} G H)
    (MI:MirzakhaniIntegration G H T)

include T MI in
/-- The exact same single-curve WP mean has the exponential physical-boundary
bound at EVERY nonnegative physical length, including above collar scale. -/
theorem actual_planar_all_length_mean_upper (g n:ℕ)(hg:2≤g)(hn:2≤n)
    (k:ℕ)(hk:2≤k)(hkn:k≤n)(L:ℝ)(hL:0≤L):
    (∫X:G.Moduli g n (fun _=>0),(H.planarCount X k L:ℝ)∂wpProbability G g n)≤
      Real.exp L*primitivePlanarFirstBase P g n k L:=by
  rw [single_planar_mean G H T MI hg k hk L]
  exact general_planar_one_star_window_cut_upper P G g n k hg hn hk hkn L hL

include T MI in
/-- Source equation super-one-waist, with ONE central-coefficient threshold
before ALL g,n,k,L. The actual physical Q and all original cusp types are
retained. The constant 3 comes from the proved coefficient ratio 3. -/
theorem actual_supercritical_one_waist_bound :
    ∃A:ℝ,0<A ∧ ∀g n:ℕ,2≤g→2≤n→
      A≤ min (2*(g:ℝ)-1) ((n-1:ℕ):ℝ)→
      let x:=primitiveSaddleX g n
      let Q:=primitivePlanarEffectiveScale g n
      0<Q ∧ ∀k:ℕ,2≤k→k≤n→∀L:ℝ,0≤L→
        (∫X:G.Moduli g n (fun _=>0),(H.planarCount X k L:ℝ)∂wpProbability G g n)≤
          3*Q*L^2*generalPlanarTypeWeight P k x*Real.exp L:=by
  obtain ⟨A,hA,hbase⟩:=primitive_planar_first_base_bound P
  refine ⟨A,hA,?_⟩
  intro g n hg hn hsize
  obtain ⟨hQ,hb⟩:=hbase g n hg hn hsize
  refine ⟨hQ,?_⟩
  intro k hk hkn L hL
  have hroot:Real.sqrt (primitivePlanarEffectiveScale g n)≠0:=(Real.sqrt_pos.mpr hQ).ne'
  have hbL:=hb k hk hkn (L*Real.sqrt (primitivePlanarEffectiveScale g n))
  rw [mul_div_cancel_right₀ L hroot,mul_pow,Real.sq_sqrt hQ.le] at hbL
  have hmean:=actual_planar_all_length_mean_upper H T MI g n hg hn k hk hkn L hL
  have hweight:generalPlanarTypeWeight P k (primitiveSaddleX g n)=
      2*primitivePlanarWeight P k*(primitiveSaddleX g n)^(k-2):=by
    rw [generalPlanarTypeWeight,ite_eq_left hk]
  apply hmean.trans
  calc
    _≤Real.exp L*(6*(L^2*primitivePlanarEffectiveScale g n)*primitivePlanarWeight P k*
        (primitiveSaddleX g n)^(k-2)):=mul_le_mul_of_nonneg_left hbL (Real.exp_pos _).le
    _=_:=by rw [hweight];ring

end WP.V5.Stage1.SupercriticalPlanarScore
