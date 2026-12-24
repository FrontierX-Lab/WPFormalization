import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldNodalVertical
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinVertical

/-! The vertical frame at every collision, including simultaneous degenerations. -/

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

theorem spin_collision_rank (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0) :
    Function.Surjective (fderiv ℂ (m₀) x) ∧
      ∃ v, fderiv ℂ (m₀) x v = 0 ∧ fderiv ℂ ((F).density i t) x v ≠ 0 := by
  change (F).density i t ((R₀) ((R₀).symm x)) = 0 at hz
  rw [ContinuousLinearEquiv.apply_symm_apply] at hz
  exact ⟨Fibre.Arc.collision_rank hr (F) (atlas h₁) ((P).pairs (atlas hr) hr) i hx t
    (((F).zero_iff hr i t hx).mp hz), (F).collision_vertical hr (atlas hr) (atlas h₁) i hx t hz⟩

theorem spin_frame_all (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0) :
    ∃ Y : V → V, AnalyticAt ℂ Y x ∧
      ∀ᶠ y in 𝓝 x, fderiv ℂ (m₀) y (Y y) = 0 ∧
        fderiv ℂ ((F).density i t) y (Y y) = 1 ∧
        ∀ u, fderiv ℂ (m₀) y u = 0 → u = fderiv ℂ ((F).density i t) y u • Y y := by
  obtain ⟨hrk,v,hv,hw⟩ := spin_collision_rank hr i hx t hz
  exact Transverse.pair_frame (Collision.dimension_succ hr) ((F).analytic i x hx)
    ((F).analytic_density i t x hx) hrk v hv hw

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
