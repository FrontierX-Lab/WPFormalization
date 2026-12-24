import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialBaseWallEnumeration
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNTwistStripAlgebra

/-! Once a contact has its two original side primitive values, finite
linearity and the exact physical period enumeration give the total
length contraction over the original quotient triangles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource

private theorem actual_origin_cyclic_log_lambda_pair_sum_left {ι : Type*}
    (F : Finset ι) (u : ι → Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    actualOriginCyclicLogLambdaPair (fun k => ∑ i ∈ F, u i k) v =
      ∑ i ∈ F, actualOriginCyclicLogLambdaPair (u i) v := by
  unfold actualOriginCyclicLogLambdaPair
  rw [←Finset.mul_sum]
  simp only [Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Contact[" a "]" => ActualOriginAxialBaseWallContacts S i a

/-- The literal quotient-tile contraction sums all single-lift
contributions in their original ordered physical cuff period. -/
theorem actual_origin_fn_cyclic_sum_to_physical_period
    (a : PSLAxis Δ) [Fintype Cell] [DecidableEq Cell] [Fintype Contact[a]]
    {N : ℕ} (e : Fin N ≃ Contact[a])
    (u v : Cell → Fin 3 → ℝ) (w : Contact[a] → Fin 3 → ℝ)
    (hEdge : ∀ t k, u t k =
      ∑ c ∈ Finset.univ.filter (fun c : Contact[a] => c.val.1 = t), w c k) :
    (∑ t, actualOriginCyclicLogLambdaPair (u t) (v t)) =
      ∑ j, actualOriginCyclicLogLambdaPair (w (e j)) (v (e j).val.1) := by
  calc
    _ = ∑ t : Cell,
        ∑ c ∈ Finset.univ.filter (fun c : Contact[a] => c.val.1 = t),
          actualOriginCyclicLogLambdaPair (w c) (v t) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [show u t = _ from funext (hEdge t),actual_origin_cyclic_log_lambda_pair_sum_left]
    _ = ∑ t : Cell,
        ∑ c ∈ Finset.univ.filter (fun c : Contact[a] => c.val.1 = t),
          actualOriginCyclicLogLambdaPair (w c) (v c.val.1) := by
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro c hc
      rw [(Finset.mem_filter.mp hc).2]
    _ = _ := actual_origin_axial_base_wall_sum_by_period S i a e _

/-- Given the actual single-contact primitive readouts and exact
primitive difference at the closing deck pairing, the full cyclic
quotient sum has the signed FN cuff-length contraction. -/
theorem actual_origin_fn_cyclic_sum_eq_of_complete_physical_strip
    (a : PSLAxis Δ) [Fintype Cell] [DecidableEq Cell] [Fintype Contact[a]]
    {N : ℕ} (e : Fin N ≃ Contact[a])
    (u v : Cell → Fin 3 → ℝ) (w : Contact[a] → Fin 3 → ℝ)
    (hEdge : ∀ t k, u t k =
      ∑ c ∈ Finset.univ.filter (fun c : Contact[a] => c.val.1 = t), w c k)
    (P : ℕ → ℝ) (dl s : ℝ) (hP : P N = P 0 + dl/2)
    (hLocal : ∀ j : Fin N, actualOriginCyclicLogLambdaPair (w (e j)) (v (e j).val.1) =
      s * (2 * (P j.val - P (j.val+1)))) :
    ∑ t, actualOriginCyclicLogLambdaPair (u t) (v t) = -s*dl := by
  rw [actual_origin_fn_cyclic_sum_to_physical_period S i a e u v w hEdge]
  simp_rw [hLocal]
  rw [←Finset.mul_sum]
  have hSum : (∑ j : Fin N, 2*(P j.val-P (j.val+1))) = -dl := by
    rw [show (∑ j : Fin N, 2*(P j.val-P (j.val+1))) =
      ∑ j ∈ Finset.range N, 2*(P j-P (j+1)) from
        Fin.sum_univ_eq_sum_range (fun j : ℕ => 2*(P j-P (j+1))) N]
    exact actual_origin_twist_strip_contraction N P (fun j => 2*(P j-P (j+1))) dl
      (fun _ _ => rfl) hP
  rw [hSum]
  ring

end WP.V5.Brownian.BC
