import Papers.WP.Proof.Local.MarkedPatchHigh
import Papers.WP.Proof.Local.MarkedPhysicalEvent
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalFixedSize

/-! A small angle cutoff for original trees at half type, conditioned on leaf count. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

open private originalHalfType_size_atom_lower from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalFixedSize

def visitCut (N : ℕ) := Real.pi / (2 * (N:ℝ)^5)

theorem visitCut_pos {N : ℕ} (hn : 0 < N) : 0 < visitCut N := by
  unfold visitCut
  positivity

theorem visitCut_le {N : ℕ} (hn : 0 < N) : visitCut N ≤ Real.pi / 2 := by
  have he : 1 ≤ (N:ℝ)^5 := one_le_pow₀ (by exact_mod_cast hn)
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)

theorem child_visit_cut_vanishes :
    Tendsto (fun N => (ChildLaw.conditionedChild N).real
      (originalContourSmallAngleEvent (visitCut N))) atTop (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := originalHalfType_size_atom_lower
  obtain ⟨C,hC,hb⟩ := fixedSizeTreeMeasure_original_small_angle_bound
  have hl : Tendsto (fun N : ℕ => (C.toReal * Real.pi / c) / (N:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp
      tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0,h] with N hn ha
  have hm := hb (visitCut N) _ halfType.property N hn
  let M := criticalTreeMeasure (Real.pi / 2) {t : FiniteTree | t.1.numLeaves = N}
  change c / (N:ℝ)^2 ≤ M.toReal at ha
  have hp : 0 < M.toReal := lt_of_lt_of_le (by positivity) ha
  have hp' : M ≠ 0 := (ENNReal.toReal_pos_iff.mp hp).1.ne'
  rw [ChildLaw.conditionedChild_eq_fixedSize _ hn]
  have hu := ENNReal.toReal_mono (by
    change M⁻¹ * ((2*N-1:ℕ):ℝ≥0∞) * (C * ENNReal.ofReal (visitCut N)) ≠ ∞
    finiteness) hm
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (visitCut_pos hn).le] at hu
  have he : ((2*N-1:ℕ):ℝ) ≤ 2 * (N:ℝ) := by exact_mod_cast Nat.sub_le (2*N) 1
  refine hu.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul (inv_anti₀ (by positivity) ha) he (by positivity) (by positivity))
    (show 0 ≤ C.toReal * visitCut N from
       mul_nonneg ENNReal.toReal_nonneg (visitCut_pos hn).le)).trans ?_)
  unfold visitCut
  exact le_of_eq (by field_simp)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
