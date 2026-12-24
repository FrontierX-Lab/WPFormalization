import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutJoint

/-! Products of density factors for commuting normalized twists. -/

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

variable {κ : Type} (Ω : Alt d 2)
  (T : κ → RealModel d) (q : κ → RealModel d →L[ℝ] ℝ) (θ : κ → Alt d 1)

private theorem joint_pair (q : V →L[ℝ] ℝ) (θ : Alt d 1) (u v : V) :
    realModelOneWedge q θ ![u, v] = q u * θ ![v] - q v * θ ![u] := by
  rw [realModelOneWedge_apply, Fin.sum_univ_two]
  have h₀ : (0 : Fin 2).removeNth ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have h₁ : (1 : Fin 2).removeNth ![u,v] = ![u] := by funext i; fin_cases i; rfl
  simp [h₀, h₁, sub_eq_add_neg]

theorem joint_density (hT : ∀ i, θ i ![T i] = 1)
    (hθ : ∀ i j, i ≠ j → θ i ![T j] = 0) (hq : ∀ i j, q i (T j) = 0)
    (hΩ : ∀ i v, Ω ![T i, v] = -q i v) (s : κ → ℝ) (S : Finset κ) :
    liouville (Ω + ∑ i ∈ S, realModelOneWedge (s i • q i) (θ i)) =
      (∏ i ∈ S, (1 + s i)) * liouville Ω := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let P : Alt d 2 := ∑ j ∈ S, realModelOneWedge (s j • q j) (θ j)
    have hp (v : V) : P ![T i, v] = 0 := by
      let B : Alt d 2 →ₗ[ℝ] ℝ :=
        ⟨⟨fun Q => Q ![T i, v], fun _ _ => rfl⟩, fun _ _ => rfl⟩
      change B P = 0
      unfold P
      rw [map_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      change realModelOneWedge (s j • q j) (θ j) ![T i, v] = 0
      have hne : j ≠ i := by rintro rfl; contradiction
      rw [joint_pair, smul_apply, hq, hθ _ _ hne, mul_zero, smul_zero,
        zero_mul, sub_zero]
    have hh (v : V) : (Ω + P) ![T i, v] = -q i v := by
      rw [ContinuousAlternatingMap.add_apply, hp, add_zero, hΩ]
    rw [Finset.sum_insert hi, add_comm (realModelOneWedge _ _), ← add_assoc,
      twist_density _ _ _ _ (hT i) hh (s i), Finset.prod_insert hi, ih, mul_assoc]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
