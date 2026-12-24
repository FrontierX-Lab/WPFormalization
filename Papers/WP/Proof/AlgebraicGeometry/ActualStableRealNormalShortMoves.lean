import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalShortActive

/-! A product of adjoining equal lengths must change the root wall. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods


namespace Short

open OrderTrace

theorem same_abs {A B : SL(2, ℝ)} (h : same A B) : |tau A| = |tau B| := by
  rcases h with h|h
  · rw [h]
  rw [h,tau_neg,abs_neg]

theorem diagonal_abs {x y : ℝ} (he : |tau (diagonal x)| = |tau (diagonal y)|) :
    x = y ∨ x = -y := by
  have h (z : ℝ) : |tau (diagonal z)| = 2 * Real.cosh (|z / 2|) := by
    rw [tau,← Matrix.trace_fin_two,trace_diagonal,Real.cosh_abs,
      abs_of_pos (mul_pos (by norm_num) (Real.cosh_pos _))]
  rw [h,h,mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)] at he
  have hh := Real.cosh_strictMonoOn.injOn (mem_Ici.mpr (abs_nonneg (x / 2)))
    (mem_Ici.mpr (abs_nonneg (y / 2))) he
  rcases abs_eq_abs.mp hh with e|e
  · exact Or.inl (by linarith)
  exact Or.inr (by linarith)

local notation "m" => matrix o ho i

include hG in
theorem must_move [IsCancelSMul G ℍ] {x : ℝ} (hx : period o ho i G x)
    {a b : G} (ha : same (m a) (diagonal (-x)))
    (he : |tau (m b)| = |tau (m (b * a))|) : i ≠ move hG b i := by
  intro hf
  obtain ⟨k,hk⟩ := fix_shift hG o ho i hx b hf.symm
  rw [matrix_mul,same_abs hk,same_abs (hk.mul ha),← diagonal_add] at he
  rcases diagonal_abs he with h|h
  · linarith [hx.1]
  have hp : (2 * k - 1 : ℝ) * x = 0 := by linarith
  have hq : (2 * k - 1 : ℝ) = 0 := (mul_eq_zero.mp hp).resolve_right hx.1.ne'
  have hz : (2 * k - 1 : ℤ) = 0 := by exact_mod_cast hq
  omega

end Short

end WP.Geometry.HyperbolicGaps.Normal
