import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeBand

/-! Perform all cancellations at finite height before taking any improper integral. -/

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

variable (H : Height (stable_succ hr))

set_option maxHeartbeats 1600000 in
-- Use only integrals with a finite height until the two Stokes identities are combined.
theorem band_integral (ε s R : ℝ) (hs : 0 < s)
    (h₀ : ∀ l, Integrable fun y => (W₂) H R (i₀ l) y *
      K.heightCapFlux 0 ε (deriv (rise s)) l y)
    (h₁ : ∀ l, Integrable fun y => (W₂) H R (i₀ l) y * K.heightCapFlux 1 ε (rise s) l y) :
    (∀ l, Integrable fun y => (W₂) H R (i₀ l) y * K.bandDefect ε s l y) ∧
    K.bandIntegral H ε s R =
      (∑ l, ∫ y, (W₂) H R (i₀ l) y * K.heightCapFlux 0 ε (deriv (rise s)) l y) -
      (∑ l, ∫ y, (W₂) H R (i₀ l) y * K.baseDensity (deriv (deriv (rise s))) l y) -
      (∑ l, ∫ y, (W₂) H R (i₀ l) y *
        (deriv (rise s) (K.moment (i₀ l) y) * K.heightCapCoeff 0 ε l y)) -
      2 * ∑ l, ∫ y, (W₂) H R (i₀ l) y * K.heightCapFlux 1 ε (rise s) l y := by
  have hi (l : b₀) := (h₀ l).sub ((K.height_base_limit H s l).1 R)
  have hj (l : b₀) := (hi l).sub ((K.height_slope_limit H ε hs l).2.1 R)
  constructor
  · intro l
    simp only [bandDefect, mul_sub, mul_left_comm _ (2 : ℝ)]
    exact (hj l).sub ((h₁ l).const_mul 2)
  unfold bandIntegral
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [bandDefect, mul_sub, mul_left_comm _ (2 : ℝ)]
  rw [← integral_sub (h₀ l) ((K.height_base_limit H s l).1 R), ← integral_const_mul]
  exact (integral_sub (hj l) ((h₁ l).const_mul 2)).trans
    (congrArg (· - _) (integral_sub (hi l) ((K.height_slope_limit H ε hs l).2.1 R)))

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
