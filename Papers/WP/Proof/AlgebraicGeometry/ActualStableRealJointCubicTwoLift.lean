import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossWaist
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossMajorant

/-! A uniform local bound for lifting the fast waist field across an atlas overlap. -/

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

theorem lift_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} {φ : E → E}
    (h : ContDiffAt ℝ 1 φ x) (hi : Function.Injective (fderiv ℝ φ x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ v, ‖v‖ ≤ C * ‖fderiv ℝ φ y v‖ := by
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ φ x).toLinearMap hi).toContinuousLinearEquiv
  let D := ‖(e.symm : E →L[ℝ] E)‖ + 1
  have hd : 0 < D := by unfold D; positivity
  refine ⟨2 * D,by positivity,?_⟩
  have ht := h.continuousAt_fderiv (by simp)
  have hp := (ht.sub_const (fderiv ℝ φ x)).norm.eventually
    (gt_mem_nhds (show ‖fderiv ℝ φ x - fderiv ℝ φ x‖ < 1 / (2 * D) by
      rw [sub_self,norm_zero]; positivity))
  filter_upwards [hp] with y hy v
  have ha : ‖v‖ ≤ D * ‖fderiv ℝ φ x v‖ := by
    have he := (e.symm : E →L[ℝ] E).le_opNorm (e v)
    rw [ContinuousLinearEquiv.coe_coe,e.symm_apply_apply] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hb := (fderiv ℝ φ y - fderiv ℝ φ x).le_opNorm v
  rw [sub_apply,norm_sub_rev] at hb
  have hc := (norm_le_norm_sub_add (fderiv ℝ φ x v) (fderiv ℝ φ y v)).trans
    (add_le_add_left hb _)
  have hh := le_of_lt ((lt_div_iff₀ (by positivity : 0 < 2 * D)).mp
    (show ‖fderiv ℝ φ y - fderiv ℝ φ x‖ < 1 / (2 * D) from hy))
  linarith only [ha, mul_le_mul_of_nonneg_left hc hd.le,
    mul_le_mul_of_nonneg_right hh (norm_nonneg v)]

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
