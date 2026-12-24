import Papers.WP.Proof.Spectral.Supercritical.PlanarScores.OneWaist

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.SupercriticalPlanarScore
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open scoped ENNReal _root_.Topology

/-- Tilting the SAME original cusp-type coefficient absorbs the physical
boundary exponential for the linearly growing score window. -/
lemma type_weight_score_tilt (P:PsiTheory)(k:ℕ)(hk:2≤k)(x alpha:ℝ):
    generalPlanarTypeWeight P k x*Real.exp (alpha*((k:ℝ)-1))=
      generalPlanarTypeWeight P k (x*Real.exp alpha)*Real.exp alpha:=by
  have hc:((k-2:ℕ):ℝ)=(k:ℝ)-2:=by rw [Nat.cast_sub hk];norm_num
  have he:Real.exp (alpha*((k:ℝ)-1))=Real.exp alpha^(k-2)*Real.exp alpha:=by
    rw [←Real.exp_nat_mul,←Real.exp_add]
    congr 1
    rw [hc]
    ring
  rw [generalPlanarTypeWeight,ite_eq_left hk,generalPlanarTypeWeight,ite_eq_left hk,mul_pow,he]
  ring

/-- The actual physical radius corresponding to sqrt(Q)*ell/(k-1)<=t. -/
def scoreWaistRadius (g n k:ℕ)(t:ℝ):ℝ:=
  t*((k:ℝ)-1)/Real.sqrt (primitivePlanarEffectiveScale g n)

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    (H:HyperbolicCurveGeometry.{u,v,w} G)(T:MulticurveTopology.{u,v,w,z} G H)
    (MI:MirzakhaniIntegration G H T)

include T MI in
/-- Actual one-score-window means, for all original cusp types, with the
boundary exponential absorbed at the literal tilted saddle. No law is assumed. -/
theorem actual_planar_score_type_mean :
    ∃A:ℝ,0<A ∧ ∀g n:ℕ,2≤g→2≤n→
      A≤ min (2*(g:ℝ)-1) ((n-1:ℕ):ℝ)→
      let x:=primitiveSaddleX g n
      let Q:=primitivePlanarEffectiveScale g n
      0<Q ∧ ∀k:ℕ,2≤k→k≤n→∀t:ℝ,0≤t→
        (∫X:G.Moduli g n (fun _=>0),(H.planarCount X k (scoreWaistRadius g n k t):ℝ)
          ∂wpProbability G g n)≤
        3*t^2*((k:ℝ)-1)^2*generalPlanarTypeWeight P k (x*Real.exp (t/Real.sqrt Q))*
          Real.exp (t/Real.sqrt Q):=by
  obtain ⟨A,hA,hbound⟩:=actual_supercritical_one_waist_bound H T MI
  refine ⟨A,hA,?_⟩
  intro g n hg hn hsize
  obtain ⟨hQ,hb⟩:=hbound g n hg hn hsize
  refine ⟨hQ,?_⟩
  intro k hk hkn t ht
  have hk0:0≤(k:ℝ)-1:=by
    have hh:(2:ℝ)≤k:=by exact_mod_cast hk
    linarith
  have hL:0 ≤ scoreWaistRadius g n k t:=div_nonneg (mul_nonneg ht hk0) (Real.sqrt_nonneg _)
  have h:=hb k hk hkn _ hL
  have hcoeff:3*primitivePlanarEffectiveScale g n*(scoreWaistRadius g n k t)^2=
      3*t^2*((k:ℝ)-1)^2:=by
    unfold scoreWaistRadius
    rw [div_pow,Real.sq_sqrt hQ.le]
    field_simp
  have hrad:scoreWaistRadius g n k t=(t/Real.sqrt (primitivePlanarEffectiveScale g n))*((k:ℝ)-1):=by
    unfold scoreWaistRadius
    ring
  apply h.trans_eq
  rw [hcoeff]
  calc
    _=(3*t^2*((k:ℝ)-1)^2)*(generalPlanarTypeWeight P k (primitiveSaddleX g n)*
        Real.exp ((t/Real.sqrt (primitivePlanarEffectiveScale g n))*((k:ℝ)-1))):=by
      rw [hrad]
      ring
    _=_:=by rw [type_weight_score_tilt P k hk];ring

end WP.V5.Stage1.SupercriticalPlanarScore
