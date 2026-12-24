import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLabelledImage
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassCuspUnitFrame

/-! A primitive short displacement forces membership in any prescribed filled cusp neighbourhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

theorem unit_short {y : ℝ} (hy : 0 < y) (P A : SL₂) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hA : ∀ z : ℍ, A • (P • z) = P • (s +ᵥ z)) (z : ℍ)
    (hd : dist z (A • z) < 2 * Real.arsinh (1 / (2 * y))) : y < (P⁻¹ • z).im := by
  let w := P⁻¹ • z
  have hw : P • w = z := smul_inv_smul P z
  rw [← hw,hA,(isometry_smul ℍ P).dist_eq,
    UpperHalfPlane.dist_eq,UpperHalfPlane.vadd_im,
    ← sq,Real.sqrt_sq w.im_pos.le] at hd
  have he : dist (w : ℂ) (↑(s +ᵥ w) : ℂ) = 1 := by
    rw [UpperHalfPlane.coe_vadd,dist_comm,dist_eq_norm,add_sub_cancel_right,Complex.norm_real]
    rcases hs with h|h <;> simp [h]
  rw [he,mul_lt_mul_iff_right₀ (show (0:ℝ)<2 by norm_num),Real.arsinh_lt_arsinh] at hd
  have hf := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hd
  change y < w.im
  linarith

theorem cusp_short (Γ : Subgroup SL₂) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : ParabolicCuspClass Γ) (U : Set (FilledPoint Γ)) (hu : U ∈ 𝓝 (newPoint Γ c)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : primitiveParabolics Γ),
      Quotient.mk (parabolicCuspSetoid Γ) a = c → ∀ z : ℍ,
        dist z ((a.val : SL₂) • z) < ε → oldPoint Γ (OrbitSurface.projection Γ z) ∈ U := by
  let o : FillDisk := ⟨0,by simpa only [norm_zero] using cuspDiskRadius_pos fillCut⟩
  have hu' : U ∈ 𝓝 (centerChart Γ c o) := by simpa [centerChart,o] using hu
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp ((continuous_centerChart Γ c).continuousAt hu')
  let y := max (uniformHeight fillCut) (max 0 (-Real.log δ / (2*Real.pi))) + 1
  have hy : 0 < y := by
    have hm := (le_max_left (0:ℝ) (-Real.log δ / (2*Real.pi))).trans
      (le_max_right (uniformHeight fillCut) _)
    unfold y
    linarith
  refine ⟨2 * Real.arsinh (1 / (2 * y)),mul_pos two_pos
    (Real.arsinh_pos_iff.mpr (by positivity)),fun a ha z hz => ?_⟩
  obtain ⟨g,s,hs,he⟩ := group_parabolic_unit_frame Γ c a ha
  let P := (g : SL₂) * classUnitFrame Γ c
  have hw := unit_short hy P a.val s hs he z hz
  have ht : uniformHeight fillCut < (P⁻¹ • z).im :=
    (lt_add_of_le_of_pos (le_max_left _ _) one_pos).trans hw
  have hv := oldPoint_mem_center_source_of_unit_height Γ c g z ht
  let v : FillDisk := ⟨centerFilledChart Γ c (oldPoint Γ (OrbitSurface.projection Γ z)),by
    have hh := (centerFilledChart Γ c).map_source hv
    rwa [centerFilledChart_target] at hh⟩
  have hread : centerChart Γ c v = oldPoint Γ (OrbitSurface.projection Γ z) := by
    have hh := (centerFilledChart Γ c).left_inv hv
    rw [centerFilledChart_symm_apply Γ c _ v.property] at hh
    exact hh
  rw [← hread]
  apply hB
  change dist (centerFilledChart Γ c (oldPoint Γ (OrbitSurface.projection Γ z))) (0:ℂ) < δ
  rw [dist_zero_right,class_center_coordinate_all_decks Γ c g z ht,expDisk_norm,
    UpperHalfPlane.coe_im,← Real.exp_log hδ,Real.exp_lt_exp]
  have hlog : -Real.log δ / (2*Real.pi) < (P⁻¹ • z).im :=
    (lt_add_of_le_of_pos ((le_max_right _ _).trans (le_max_right _ _)) one_pos).trans hw
  have hb := (div_lt_iff₀ (by positivity)).mp hlog
  unfold P at hb
  nlinarith only [hb]

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
