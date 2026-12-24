import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFoldEnergy

/-! Control the additional contraction using only the ordinary norm of the smooth background. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

open Collision (stable_succ)
open Surface Forget.Fibre Forget.Fibre.System Relative

namespace Drop.MeasuredCut

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁
local notation "c₁" => complexify d₁
local notation "I₁" => Index (families hr₁)

local notation "P₁" => actualWPPeripheral g (n + 1) hr₁
local notation "D₁" => actualWPPants g (n + 1) hr₁
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₁" i:max z:max => Pieces.curve (domains hr₁) i (c₁ z)
attribute [local instance] finiteType
open Sparse
local notation "Y₀" => realDiagram (arrows hr)
local notation "J₀" => SmoothCurves.rotation d₁

open Physical.Weak Forget.Descent WP.External.TopPairing
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Ω₁" i:max y:max => K.N.metrics.curvature 0 i y

theorem fold_slot {d : ℕ} (Q P : Alt d 2) (ξ : RealModel d →L[ℝ] ℝ)
    (Y v : RealModel d) {m R C D H : ℝ} {M : ℕ} (hm : 0 < m) (hu : m ≤ 1)
    (hR : ‖P‖ ≤ R) (hY : ‖Y‖ ≤ C * m ^ M) (hv : ‖v‖ ^ 2 ≤ H)
    (hg : ((ξ + capSlot Q Y) v) ^ 2 ≤ D * m ^ M * H) :
    ((ξ + capSlot (Q + P) Y) v) ^ 2 ≤ (2 * D + 2 * (R * C) ^ 2) * m ^ M * H := by
  have he : (ξ + capSlot (Q + P) Y) v = (ξ + capSlot Q Y) v + capSlot P Y v := by
    rw [add_apply,add_apply,cap_slot_apply,cap_slot_apply,cap_slot_apply,
      ContinuousAlternatingMap.add_apply,add_assoc]
  have hP := P.le_opNorm ![Y,v]
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hP
  have ha : ‖capSlot P Y v‖ ≤ R * (C * m ^ M * ‖v‖) := by
    rw [cap_slot_apply]
    exact hP.trans (mul_le_mul hR (mul_le_mul_of_nonneg_right hY (norm_nonneg _))
      (by positivity) ((norm_nonneg _).trans hR))
  have hb : (capSlot P Y v) ^ 2 ≤ (R * C) ^ 2 * m ^ M * H := by
    rw [← sq_abs,← Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans ?_
    have ht := mul_le_mul (pow_le_pow_of_le_one hm.le hu (show M ≤ M * 2 by omega))
      hv (sq_nonneg _) (pow_nonneg hm.le _)
    calc
      _ = (R * C) ^ 2 * (m ^ (M * 2) * ‖v‖ ^ 2) := by rw [pow_mul]; ring
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
  rw [he]
  linarith only [hg,hb,sq_nonneg ((ξ + capSlot Q Y) v - capSlot P Y v)]

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
