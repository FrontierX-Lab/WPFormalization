import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNMatrix
import Papers.WP.Proof.Analysis.Cohomology.ActualRealModelExteriorLeibniz

/-! A twist direction determines the full change in the exterior density of a symplectic cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

private theorem shear_det (T : V) (q : V →L[ℝ] ℝ) :
    (ContinuousLinearMap.id ℝ V + q.smulRight T).det = 1 + q T := by
  let N := Fin (2 * d)
  let A : Matrix N (Fin 1) ℝ := Matrix.of fun i _ => T i
  let b := Pi.basisFun ℝ N
  let B : Matrix (Fin 1) N ℝ := Matrix.of fun _ j => q (b j)
  let F : V →L[ℝ] V := ContinuousLinearMap.id ℝ V + q.smulRight T
  have he : LinearMap.toMatrix b b F.toLinearMap = 1 + A * B := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b j i + q (b j) * T i = _
    simp [b, Matrix.mul_apply, Matrix.one_apply, A, B, mul_comm, Pi.single_apply]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, he,
    Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, A, B, Matrix.of_apply]
  congr 1
  have hb : (∑ i, T i • b i) = T := b.sum_repr T
  calc
    _ = q (∑ i, T i • b i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    _ = _ := congrArg q hb

private theorem wedge_pair (q : V →L[ℝ] ℝ) (θ : Alt d 1) (u v : V) :
    realModelOneWedge q θ ![u, v] = q u * θ ![v] - q v * θ ![u] := by
  rw [realModelOneWedge_apply, Fin.sum_univ_two]
  have h₀ : (0 : Fin 2).removeNth ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have h₁ : (1 : Fin 2).removeNth ![u,v] = ![u] := by funext i; fin_cases i; rfl
  simp [h₀, h₁, sub_eq_add_neg]

theorem twist_density (T : V) (Q : Alt d 2) (θ : Alt d 1) (μ : V →L[ℝ] ℝ)
    (hθ : θ ![T] = 1) (hQ : ∀ v, Q ![T, v] = -μ v) (s : ℝ) :
    liouville (Q + realModelOneWedge (s • μ) θ) = (1 + s) * liouville Q := by
  let u := (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).symm θ
  have hu (v : V) : u v = θ ![v] := by
    change u (![v] 0) = _
    exact congrArg (fun f : Alt d 1 => f ![v])
      ((ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).apply_symm_apply θ)
  let t := s • u
  let A := ContinuousLinearMap.id ℝ V + t.smulRight T
  have ha : A.det = 1 + s := by rw [shear_det]; simp [t, hu, hθ]
  have hμ : μ T = 0 := by
    have h := swap_pair Q T T
    rw [hQ] at h
    linarith
  have he : Q.compContinuousLinearMap A = Q + realModelOneWedge (s • μ) θ := by
    apply bilinear_injective
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change Q (A ∘ ![x, y]) = (Q + realModelOneWedge (s • μ) θ) ![x, y]
    rw [show A ∘ ![x, y] = ![A x, A y] by funext i; fin_cases i <;> rfl,
      ContinuousAlternatingMap.add_apply, wedge_pair]
    change bilinear Q (x + t x • T) (y + t y • T) = _
    have hb (v : V) : bilinear Q T v = -μ v := hQ v
    have hc (v : V) : bilinear Q v T = μ v := by
      change Q ![v, T] = _
      rw [swap_pair, hQ, neg_neg]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hb, hc, hμ,
      smul_eq_mul, t, smul_apply, hu]
    change Q ![x,y] + _ + _ = _
    ring
  rw [← he, liouville_pullback, ha]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
