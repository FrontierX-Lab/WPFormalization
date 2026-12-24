import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLogRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDensityChange

/-! The hyperbolic metric ratio on the actual curve, from any two compatible curvatures. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface

open Physical.Liouville ComplexEtale.Pieces.Moving.FibreIntegral
open ComplexEtale.Pieces.Moving.FibreIntegral.Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Z₀" => (ver E 1, ver E Complex.I)
variable {hr} {C}


variable (S : System (Drop.forget hr) C)
  {J : E →L[ℝ] E} {x : E} {K : Cover (Fin S.size) J x}
  {A B : Curvature K} {φ ψ : Fin S.size → E × ℂ → ℝ}

theorem small_cover (y : Surface hr C) :
    ∃ i, ∃ z ∈ ball (0 : ℂ) (S.disk i).small.r, (S.disk i).small.point z = y.point := by
  obtain ⟨i, z, hz, he⟩ := S.covers ⟨y.point, y.ground⟩
  have hi : (S.disk i).r / 4 ≤ (S.disk i).small.r := by
    change (S.disk i).r / 4 ≤ (S.disk i).r * (2 / 3)
    linarith [(S.disk i).pos]
  exact ⟨i, z, ball_subset_ball hi hz, he⟩

variable (hk : ∀ i j, (K.change i j).coord = (S.disk i).small.change (S.disk j).small)

include hk in
theorem ratio_agrees (h : Hyperbolic A φ) (h' : Hyperbolic B ψ)
    (i j : Fin S.size) {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r)
    (hw : w ∈ ball (0 : ℂ) (S.disk j).small.r)
    (he : (S.disk i).small.point z = (S.disk j).small.point w) :
    φ i (x, z) - ψ i (x, z) = φ j (x, w) - ψ j (x, w) := by
  have hu : z ∈ (K.change i j).coord.source := by
    rw [hk]
    exact ⟨hz, w, hw, he⟩
  have hp : (K.change i j).coord z = w := by
    rw [hk]
    exact (S.disk i).small.transfer_eq (S.disk j).small hz hw he
  rw [h.log_ratio h' hu, hp]

include hk in
theorem ratio_exists (h : Hyperbolic A φ) (h' : Hyperbolic B ψ) :
    ∃ r : Surface hr C → ℝ, ∀ i, ∀ z ∈ ball (0 : ℂ) (S.disk i).small.r,
      r (parametrization hr (S.disk i).small z) = φ i (x, z) - ψ i (x, z) := by
  choose j t ht he using small_cover S
  refine ⟨fun y => φ (j y) (x, t y) - ψ (j y) (x, t y), ?_⟩
  intro i z hz
  let y := parametrization hr (S.disk i).small z
  exact ratio_agrees S hk h h' (j y) i (ht y) hz
    ((he y).trans (param_point hr (S.disk i).small hz))

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
