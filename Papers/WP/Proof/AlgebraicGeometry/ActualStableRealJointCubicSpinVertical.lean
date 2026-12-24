import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkWindow

/-! Rotate the actual collision coordinate with the old marked curve fixed locally. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set Function
open scoped Topology ContDiff Manifold UpperHalfPlane

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.Geometry.Prestable ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable Physical.Holonomy.Goldman.Periods.Filling
open Surface.Sphere.Monodromy.DiskTurn

namespace Drop

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "R₀" => complexify (WP.dimension g (n + 1))

variable (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "m₀" => Projection.onChart (F) i
local notation "idx" => Projection.onIndex (F) i
local notation "A" => Pieces.curve (P) (idx)
local notation "U₀" => LocalChart.domain (FramedChart.coordinates (Q i))

def spinRate (z : ℂ) : ℂ := z * (2 * (Real.pi : ℂ) * Complex.I)

theorem spin_frame (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hs : Smooth (A (m₀ x)).prestable.projection) :
    ∃ Y : V → V, AnalyticAt ℂ Y x ∧
      ∀ᶠ y in 𝓝 x, fderiv ℂ (m₀) y (Y y) = 0 ∧
        fderiv ℂ ((F).density i t) y (Y y) = 1 ∧
        ∀ u, fderiv ℂ (m₀) y u = 0 → u = fderiv ℂ ((F).density i t) y u • Y y := by
  change (F).density i t ((R₀) ((R₀).symm x)) = 0 at hz
  rw [ContinuousLinearEquiv.apply_symm_apply] at hz
  have hrk := (F).rank_smooth hr (atlas hr) (atlas h₁) i hx hs
  let _ := hs
  obtain ⟨v,hv,hw⟩ := (F).vertical hr (atlas hr) (atlas h₁) i hx t (𝟙 (A (m₀ x))) hz
  exact Transverse.pair_frame (Collision.dimension_succ hr) ((F).analytic i x hx)
    ((F).analytic_density i t x hx) hrk v hv hw

def spinVector (t : Fin n) (Y : V → V) (y : V) :=
  spinRate ((F).density i t y) • Y y

theorem spin_vertical (t : Fin n) {Y : V → V} {y : V}
    (hf : fderiv ℂ (m₀) y (Y y) = 0)
    (hr' : fderiv ℂ ((F).density i t) y (Y y) = 1) :
    fderiv ℂ (m₀) y (spinVector hr i t Y y) = 0 ∧
    fderiv ℂ ((F).density i t) y (spinVector hr i t Y y) =
      spinRate ((F).density i t y) := by
  simp only [spinVector,map_smul,hf,hr',smul_zero,smul_eq_mul,mul_one,and_self]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
