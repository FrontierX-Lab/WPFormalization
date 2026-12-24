import Papers.WP.Proof.Spectral.Supercritical.NestedPlanar.WeightedSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Literal physical length/twist rectangle integrals for a nested pair.
Their sum majorizes the union 'either score <= R'; the overlap is retained.
This file proves a length-integral identity, not an orbit/count identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.NestedPlanar
open WP WP.RandomGeometry WP.V5.DenseGeometry MeasureTheory Set
open scoped Classical

def nestedRectangleMoment (Q R delta:ℝ)(a b:ℕ):ℝ:=
  (∫s in Icc (0:ℝ) delta,s)*
    (∫t in Icc (0:ℝ) (min delta (R*((b:ℝ)-1)/Real.sqrt Q)),t)+
  (∫s in Icc (0:ℝ) (min delta (R*((a:ℝ)+(b:ℝ)-1)/Real.sqrt Q)),s)*
    (∫t in Icc (0:ℝ) delta,t)

lemma physical_length_integral (L:ℝ)(hL:0≤L):
    (∫s in Icc (0:ℝ) L,s)=L^2/2:=by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hL,integral_id]
  simp

lemma nested_rectangle_moment_nonneg (Q R delta:ℝ)(a b:ℕ)
    (hR:0≤R)(hd:0≤delta)(_ha:1≤a)(hb:2≤b):
    0≤nestedRectangleMoment Q R delta a b:=by
  have hbR:0≤(b:ℝ)-1:=by
    have hh:(2:ℝ)≤b:=by exact_mod_cast hb
    linarith
  have habR:0≤(a:ℝ)+(b:ℝ)-1:=by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have h1:=le_min hd (div_nonneg (mul_nonneg hR hbR) (Real.sqrt_nonneg Q))
  have h2:=le_min hd (div_nonneg (mul_nonneg hR habR) (Real.sqrt_nonneg Q))
  rw [nestedRectangleMoment,physical_length_integral delta hd,
    physical_length_integral _ h1,physical_length_integral _ h2]
  positivity

/-- Same primitive physical periods and the true two length/twist factors.
There is no extra factorial or orientation factor in this integral bound. -/
lemma nested_rectangle_moment_upper (Q R delta:ℝ)(a b:ℕ)
    (hQ:0<Q)(hR:0≤R)(hd:0≤delta)(_ha:1≤a)(hb:2≤b):
    nestedRectangleMoment Q R delta a b≤
      R^2*delta^2/(4*Q)*(((b:ℝ)-1)^2+((a:ℝ)+(b:ℝ)-1)^2):=by
  have hbR:0≤(b:ℝ)-1:=by
    have hh:(2:ℝ)≤b:=by exact_mod_cast hb
    linarith
  have habR:0≤(a:ℝ)+(b:ℝ)-1:=by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have h1:=le_min hd (div_nonneg (mul_nonneg hR hbR) (Real.sqrt_nonneg Q))
  have h2:=le_min hd (div_nonneg (mul_nonneg hR habR) (Real.sqrt_nonneg Q))
  have hs1:=pow_le_pow_left₀ h1 (min_le_right delta (R*((b:ℝ)-1)/Real.sqrt Q)) 2
  have hs2:=pow_le_pow_left₀ h2 (min_le_right delta (R*((a:ℝ)+(b:ℝ)-1)/Real.sqrt Q)) 2
  rw [nestedRectangleMoment,physical_length_integral delta hd,
    physical_length_integral _ h1,physical_length_integral _ h2]
  calc
    _≤(delta^2/2)*((R*((b:ℝ)-1)/Real.sqrt Q)^2/2)+
        ((R*((a:ℝ)+(b:ℝ)-1)/Real.sqrt Q)^2/2)*(delta^2/2):=by
      exact add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs1 (by norm_num)) (by positivity))
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs2 (by norm_num)) (by positivity))
    _=_:=by rw [div_pow,div_pow,Real.sq_sqrt hQ.le];field_simp;ring

def nestedZeroBoundaryRectangleSum (P:PsiTheory)(g n:ℕ)(R delta:ℝ):ℝ:=
  ∑j:Fin n,∑k:Fin n,
    if j.val+1+(k.val+2)≤n then
      nestedPlanarPrefactor P g n (j.val+1) (k.val+2)*
        nestedRectangleMoment (primitivePlanarEffectiveScale g n) R delta (j.val+1) (k.val+2)
    else 0

lemma nested_zero_boundary_rectangle_sum_nonneg (P:PsiTheory)(g n:ℕ)(hn:1≤n)
    (R delta:ℝ)(hR:0≤R)(hd:0≤delta):
    0≤nestedZeroBoundaryRectangleSum P g n R delta:=by
  unfold nestedZeroBoundaryRectangleSum
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro k _
  split_ifs
  · exact mul_nonneg (nested_prefactor_nonneg P g n _ _ hn)
      (nested_rectangle_moment_nonneg _ R delta _ _ hR hd (by omega) (by omega))
  · exact le_rfl

lemma nested_zero_boundary_rectangle_sum_upper (P:PsiTheory)(g n:ℕ)(hn:1≤n)
    (R delta:ℝ)(hQ:0<primitivePlanarEffectiveScale g n)(hR:0≤R)(hd:0≤delta):
    nestedZeroBoundaryRectangleSum P g n R delta≤
      R^2*delta^2/(4*primitivePlanarEffectiveScale g n)*nestedWeightedPrefactorSum P g n:=by
  have hF:0≤R^2*delta^2/(4*primitivePlanarEffectiveScale g n):=by positivity
  unfold nestedZeroBoundaryRectangleSum nestedWeightedPrefactorSum
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro k _
  split_ifs with hab
  · have hh:=mul_le_mul_of_nonneg_left
      (nested_rectangle_moment_upper _ R delta (j.val+1) (k.val+2) hQ hR hd (by omega) (by omega))
      (nested_prefactor_nonneg P g n (j.val+1) (k.val+2) hn)
    convert hh using 1;push_cast;ring
  · simp

end WP.V5.Stage1.NestedPlanar
