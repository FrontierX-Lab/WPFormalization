import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDiagonal

/-! The two derivatives of a log norm on a complex line give the slope and diagonal Levi value. -/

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
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Liouville



local notation "U₀" => complexAtlas hr
local notation "R₀" => comparisons hr
local notation "c₀" => complexify (WP.dimension g n)


variable {hr} {L : Fin n → ℝ} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}

local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E} {f : E → ℝ}

def ray (z v : E) (s : ℝ) := z + s • v

theorem ray_zero (z v : E) : ray z v 0 = z := by simp [ray]

theorem ray_derivative (z v : E) (s : ℝ) : HasDerivAt (ray z v) v s := by
  unfold ray
  simpa only [one_smul] using (((hasDerivAt_id' s).smul_const v).const_add z)

theorem line_first (h : DifferentiableAt ℝ f z) (u : E) :
    deriv (f ∘ ray z u) 0 = dir u f z := by
  have hd : DifferentiableAt ℝ f (ray z u 0) := by rwa [ray_zero]
  have ht := hd.hasFDerivAt.comp_hasDerivAt 0 (ray_derivative z u 0)
  rw [ray_zero] at ht
  exact ht.deriv

theorem line_second (h : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y) (u : E) :
    deriv (deriv (f ∘ ray z u)) 0 = dir u (dir u f) z := by
  have hr : Tendsto (ray z u) (𝓝 0) (𝓝 z) := by
    simpa only [ray_zero] using (ray_derivative z u 0).continuousAt.tendsto
  have he : deriv (f ∘ ray z u) =ᶠ[𝓝 0] dir u f ∘ ray z u := by
    filter_upwards [hr.eventually h] with t ht
    exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (ray_derivative z u t)).deriv
  have hd : ContDiffAt ℝ ∞ (dir u f) z :=
    (h.self_of_nhds.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiffAt_const
  rw [he.deriv_eq,line_first (hd.differentiableAt (by simp))]

theorem slope_line (hx : x ∈ smoothOpen hr i) (u : V) :
    N.slope i x u = (4 * π)⁻¹ * deriv (N.value i ∘ ray x (J₀ u)) 0 := by
  rw [line_first ((N.smooth i x hx).differentiableAt (by simp))]
  rfl

theorem levi_line (hx : x ∈ smoothOpen hr i) (u : V) :
    N.levi i x u (J₀ u) =
      -(4 * π)⁻¹ * (deriv (deriv (N.value i ∘ ray x u)) 0 +
        deriv (deriv (N.value i ∘ ray x (J₀ u))) 0) := by
  have hs := ((smooth_open hr i).eventually_mem hx).mono (N.smooth i)
  rw [line_second hs,line_second hs]
  unfold dir
  simp only [Scalar.levi,second_directional _ _ (N.smooth i x hx)]
  rw [rotation_two,map_neg]
  ring

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
