import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistDamped
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinBand

/-! Pair the angular pole with a covector small in the WP dual quadratic form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology WP.External Filter MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d : ℕ}
local notation "E" => RealModel d


open Annuli Boundary

theorem waist_mixed_wedge {T : E → ℝ} {m F B : ℝ} (hm : 0 < m)
    {β : Alt d 1} {ζ : E →L[ℝ] ℝ}
    (hb : ∀ u, (m * ‖β ![u]‖) ^ 2 ≤ B * T u)
    (hz : ∀ u, (ζ u) ^ 2 ≤ F * m ^ 6 * T u)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    Controlled T (F + B) (realModelOneWedge ((m ^ 2)⁻¹ • ζ) (a • β)) := by
  have h :
      realModelOneWedge ((m ^ 2)⁻¹ • ζ) (a • β) =
        realModelOneWedge ((m ^ 3)⁻¹ • ζ) (m • (a • β)) := by
    ext v
    rw [realModelOneWedge_apply,realModelOneWedge_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [smul_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
    field_simp
  rw [h]
  refine wedge_product_bound (Q := F) (A := B) (T := T) ?_ ?_
  · intro u
    rw [smul_apply,smul_eq_mul,Real.norm_eq_abs,sq_abs,mul_pow,inv_pow,
      ← pow_mul,inv_mul_le_iff₀ (by positivity)]
    exact (hz u).trans_eq (by ring)
  intro u
  rw [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,smul_eq_mul,norm_mul,norm_mul,Real.norm_of_nonneg hm.le,
    Real.norm_of_nonneg ha.1]
  exact (pow_le_pow_left₀ (by have := ha.1; positivity)
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ha.2) hm.le) 2).trans (hb u)

theorem waist_mixed_probe {T : E → ℝ} {m F B b : ℝ} (hm : 0 < m)
    {β : Alt d 1} {ζ : E →L[ℝ] ℝ}
    (hb : ∀ u, (m * ‖β ![u]‖) ^ 2 ≤ B * T u)
    (hz : ∀ u, (ζ u) ^ 2 ≤ F * m ^ 6 * T u)
    (Q A : Alt d 2)
    (hh : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ P : Alt d 2, Controlled T (F + B) P →
      ‖localizedMass Q (a • A) P‖ ≤ b)
    {k : ℕ} (hk : k < d) :
    ‖bendCoeff Q A β ζ k‖ ≤ m ^ 2 * ((∑ i : Fin d, ‖probeWeight 1 k i‖) * b) := by
  rw [← probe_flux zero_lt_one _ _ _ _ hk,Finset.sum_mul,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hnode := positiveNode_bounds zero_lt_one i
  have ha : positiveNode 1 i ∈ Set.Icc (0 : ℝ) 1 := ⟨hnode.1.le,hnode.2.2⟩
  have h := hh _ ha _ (waist_mixed_wedge hm hb hz ha)
  rw [localized_flux,flux_smul,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (m ^ 2)⁻¹),
    inv_mul_le_iff₀ (by positivity)] at h
  rw [norm_mul,mul_left_comm (m ^ 2)]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
