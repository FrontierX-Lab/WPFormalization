import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentRise

/-! The signed discrepancy uses two scalar tests supported on the same moment band. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)


local notation "W₂" => heightWeight (hr := hr)

def bandDefect (ε s : ℝ) (l : b₀) (y : V) :=
  K.heightCapFlux 0 ε (deriv (rise s)) l y -
    K.baseDensity (deriv (deriv (rise s))) l y -
    deriv (rise s) (K.moment (i₀ l) y) * K.heightCapCoeff 0 ε l y -
    2 * K.heightCapFlux 1 ε (rise s) l y

theorem band_defect_off (ε : ℝ) {s : ℝ} (hs : 0 < s) (l : b₀) (y : V)
    (hy : K.moment (i₀ l) y ∉ Set.Ioo (s / 2) (3 * s)) :
    K.bandDefect ε s l y = 0 := by
  have h : deriv (rise s) (K.moment (i₀ l) y) = 0 := by
    rcases le_or_gt (K.moment (i₀ l) y) s with hu|hu
    · exact rise_first hs hu
    exact rise_last hs (le_of_not_gt (fun hv => hy
      ⟨(half_lt_self hs).trans hu, hv.trans (by linarith)⟩))
  have h' : deriv (deriv (rise s)) (K.momentAt l y) = 0 := rise_second_off hs hy
  simp only [bandDefect, baseDensity, heightCapFlux, h, h', rise_second_off hs hy,
    zero_mul, mul_zero, sub_zero]

variable (H : Height (stable_succ hr))

def bandIntegral (ε s R : ℝ) :=
  ∑ l, ∫ y, (W₂) H R (i₀ l) y * K.bandDefect ε s l y

def bandReading (ε s : ℝ) := limUnder atTop (K.bandIntegral H ε s)

theorem height_slope_limit (ε : ℝ) {s : ℝ} (hs : 0 < s) (l : b₀) :
    let f := fun y => deriv (rise s) (K.moment (i₀ l) y) * K.heightCapCoeff 0 ε l y
    Integrable f ∧ (∀ R, Integrable fun y => (W₂) H R (i₀ l) y * f y) ∧
      Tendsto (fun R => ∫ y, (W₂) H R (i₀ l) y * f y) atTop (𝓝 (∫ y, f y)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := s) (b := 2 * s)).exists_bound_of_continuousOn
    (rise_first_smooth s).continuous.continuousOn
  refine K.height_cap_volume_limit H 0 ε (rise_first_smooth s).continuous
    (C := |C|) ?_ l
  intro z
  rcases le_or_gt z s with h|h
  · rw [rise_first hs h, norm_zero]
    exact abs_nonneg _
  rcases le_or_gt (2 * s) z with h'|h'
  · rw [rise_last hs h', norm_zero]
    exact abs_nonneg _
  exact (hC _ ⟨h.le,h'.le⟩).trans (le_abs_self _)

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
