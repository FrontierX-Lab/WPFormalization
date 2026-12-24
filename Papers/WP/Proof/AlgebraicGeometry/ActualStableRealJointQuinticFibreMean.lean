import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFibreEnergy
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusPositive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTotal

/-! Actual hyperbolic area and horizontal curvature mean on the same fibre disks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedMetric h₄)
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g n
local notation "d₅" => WP.dimension g (n + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families hr)}
    {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

section
local notation "K" => prodJ (Hermitian.J d₄)

local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k


open Puncture
local notation "R₅" b:max c:max => Relative.restrict x (residual J₄ φ₄ b c)
local notation "tr₅" b:max c:max z:max =>
  traceWedge (deformation J₄ φ₄ b (x, z)) (deformation J₄ φ₄ c (x, z))
local notation "wt₅" => S.weight k k



def fibreVolume (g n : ℕ) : ℝ := ((n : ℝ) - (2 - 2 * (g : ℝ))) * π

theorem fibreVolume_pos (h : 2 < 2 * g + n) : 0 < fibreVolume g n := by
  unfold fibreVolume
  apply mul_pos _ Real.pi_pos
  have ht : (2 : ℝ) < 2 * g + n := by exact_mod_cast h
  linarith

def diskMass (z : ℂ) : ℝ := (wt₅) z * Real.exp (φ₄ (x,z))

theorem disk_mass_ae :
    diskMass hx S k =ᵐ[volume] Thin.mass U₄ (Y) S k := by
  filter_upwards [no_origin] with z hn
  unfold diskMass Thin.mass
  by_cases hw : (wt₅) z = 0
  · rw [hw,zero_mul,zero_mul]
  have hz := S.weight_inner k (subset_tsupport _ hw)
  have ht := ball_subset_ball (S.disk k).small_lt.le hz
  have ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t :=
    fun t h => hn ((S.patch k).isolated _ (ball_subset_closedBall ht) t h)
  obtain ⟨hl,hv,_⟩ := fibre_sheet hx S k hz ho
  have hh : ∀ᶠ w in 𝓝 z, Nonempty ((Q₅).curve (D).i ((L) (x, w)) ⟶
      (Q₅).curve (D).i ((D).a w)) := by
    filter_upwards [isOpen_ball.mem_nhds ht] with w hw'
    rw [(D).sheet_at R₄ hx D₄ (atlas hr) (atlas h₅) (ball_subset_closedBall hw')]
    exact ⟨𝟙 _⟩
  have h := (leaf_read_frame N₄ U₄ hx S k (fun _ _ _ => rfl) (D) id
    (z := z) analyticAt_id (by simp) ht ho hl hv hh).1
  simp only [deriv_id,id_eq,Complex.normSq_one,Real.log_one,add_zero] at h
  rw [h]

theorem disk_mass_integrable : Integrable (diskMass hx S k) :=
  (Thin.mass_integrable U₄ (Y) S k).congr (disk_mass_ae hx S k).symm

theorem disk_mass_sum :
    (∑ k, ∫ z, diskMass hx S k z) = fibreVolume g n := by
  exact Eq.trans (Finset.sum_congr rfl fun k _ => integral_congr_ae (disk_mass_ae hx S k))
    (Thin.mass_sum U₄ (Y) S)

def diskLinear (u v : Model d₄) (z : ℂ) := diskMass hx S k z * (R₅ u v) z

theorem disk_linear_integrable (u v : Model d₄) :
    Integrable (diskLinear hx S k u v) := by
  unfold diskLinear diskMass
  simp_rw [mul_assoc]
  exact fibre_weighted_residual hx S k u v

private theorem disk_linear_mass (u v : Model d₄) :
    4 * π * (∫ z, (wt₅) z * Plane.dd (R₅ u v) z) =
      -4 * (∫ z, diskLinear hx S k u v z) - ∫ z, (wt₅) z * (tr₅ u v z) := by
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub ((disk_linear_integrable hx S k u v).const_mul _)
      (fibre_integrable_trace hx S k u v)]
  apply integral_congr_ae
  filter_upwards [no_origin] with z hz
  unfold diskLinear diskMass
  rw [mul_assoc ((wt₅) z)]
  exact fibre_weighted_mass hx S k u v hz

theorem disk_linear_sum (u v : Model d₄) :
    (∑ k, ∫ z, diskLinear hx S k u v z) = -nativeTrace hx S u v / 4 := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ =>
    disk_linear_mass hx S k u v
  rw [← Finset.mul_sum,fibre_vanishing_residual hx S u v,
    Finset.sum_sub_distrib,← Finset.mul_sum,mul_zero] at he
  unfold nativeTrace
  linear_combination he / 4

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
