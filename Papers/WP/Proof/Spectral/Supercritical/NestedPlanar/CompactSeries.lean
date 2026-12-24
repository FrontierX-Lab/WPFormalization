import Papers.WP.Proof.Spectral.Supercritical.NestedPlanar.Weights
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCompactMoment
import Papers.WP.Proof.Spectral.Supercritical.EligibleCapMass.Count

/-! Uniform summation of ALL original nested cusp coefficients. A compact
subcritical interval gives the source cubic zero without any lower saddle
bound, fixed cusp-type truncation or assumed analytic remainder estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.NestedPlanar
open WP WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseM2 Set

lemma nested_polynomial_bound (u v:ℝ)(hu:1≤u)(hv:1≤v):
    (u+1)*(v^2+(u+v)^2)≤10*u^3*v^3:=by
  have hu0:0≤u:=by linarith
  have hv0:0≤v:=by linarith
  have hu2:1≤u^2:=by nlinarith
  have hv2:1≤v^2:=by nlinarith
  have h1:u^2≤u^2*v^2:=by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hv2)]
  have h2:v^2≤u^2*v^2:=by nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hu2)]
  have hsum:v^2+(u+v)^2≤5*u^2*v^2:=by nlinarith [sq_nonneg (u-v)]
  have hmul:=mul_le_mul (show u+1≤2*u by linarith) hsum (by positivity) (by positivity)
  have hv3:v^2≤v^3:=by nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv)]
  calc
    _≤(2*u)*(5*u^2*v^2):=hmul
    _=10*u^3*v^2:=by ring
    _≤10*u^3*v^3:=mul_le_mul_of_nonneg_left hv3 (by positivity)

/-- Every finite double cusp-type sum has ONE uniform bound before all
truncations and all x in the compact interval, including x=0. -/
theorem compact_nested_weight_sum (P:PsiTheory)(z:ℝ)(hz:z∈Ico (0:ℝ) xCritical):
    ∃B:ℝ,0<B ∧∀x∈Icc (0:ℝ) z,∀A N:ℕ,
      (∑j:Fin A,∑k:Fin N,
        ((j.val:ℝ)+2)*(((k.val:ℝ)+1)^2+((j.val:ℝ)+(k.val:ℝ)+2)^2)*
          generalPlanarTypeWeight P (j.val+2) x*generalPlanarTypeWeight P (k.val+2) x)≤B:=by
  obtain ⟨C,q,hC,hq,hw⟩:=compact_type_weight_exponential P z hz
  let f:ℕ→ℝ:=fun j=>((j:ℝ)+1)^3*q^(j+2)
  have hs:Summable f:=EligibleCapMass.cubic_geometric_summable q hq
  have hf:∀j,0≤f j:=fun j=>mul_nonneg (by positivity) (pow_nonneg hq.1.le _)
  let D:ℝ:=∑'j,f j
  have hD:0≤D:=tsum_nonneg hf
  let B:ℝ:=10*C^2*(D+1)^2
  refine ⟨B,by dsimp [B];positivity,?_⟩
  intro x hx A N
  have hsum (K:ℕ):(∑j:Fin K,f j.val)≤D:=by
    rw [Fin.sum_univ_eq_sum_range f]
    exact hs.sum_le_tsum _ (fun j _=>hf j)
  calc
    _≤∑j:Fin A,∑k:Fin N,10*C^2*(f j.val*f k.val):=by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      have hp:=nested_polynomial_bound ((j.val:ℝ)+1) ((k.val:ℝ)+1) (le_add_of_nonneg_left (Nat.cast_nonneg j.val)) (le_add_of_nonneg_left (Nat.cast_nonneg k.val))
      have hwj:=hw x hx (j.val+2) (by omega)
      have hwk:=hw x hx (k.val+2) (by omega)
      have hj0:=general_planar_type_weight_nonneg P (j.val+2) x hx.1
      have hk0:=general_planar_type_weight_nonneg P (k.val+2) x hx.1
      have hprod:=mul_le_mul hwj hwk hk0 (mul_nonneg hC.le (pow_nonneg hq.1.le _))
      have hpoly:((j.val:ℝ)+2)*(((k.val:ℝ)+1)^2+((j.val:ℝ)+(k.val:ℝ)+2)^2)≤
          10*((j.val:ℝ)+1)^3*((k.val:ℝ)+1)^3:=by convert hp using 1;ring
      have hh:=mul_le_mul hpoly hprod (mul_nonneg hj0 hk0) (by positivity)
      calc
        _=(((j.val:ℝ)+2)*(((k.val:ℝ)+1)^2+((j.val:ℝ)+(k.val:ℝ)+2)^2))*
            (generalPlanarTypeWeight P (j.val+2) x*generalPlanarTypeWeight P (k.val+2) x):=by ring
        _≤_:=hh
        _=10*C^2*(f j.val*f k.val):=by dsimp [f];ring
    _=10*C^2*((∑j:Fin A,f j.val)*(∑k:Fin N,f k.val)):=by
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum,Finset.mul_sum]
    _≤10*C^2*(D*D):=mul_le_mul_of_nonneg_left
      (mul_le_mul (hsum A) (hsum N) (Finset.sum_nonneg (fun k _=>hf k.val)) hD) (by positivity)
    _≤B:=by dsimp [B];nlinarith [sq_nonneg C]

end WP.V5.Stage1.NestedPlanar
