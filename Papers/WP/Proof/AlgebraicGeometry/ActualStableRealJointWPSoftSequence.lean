import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSoftExterior

/-! A uniform compact exterior for the smooth approximants of a bounded potential. -/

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
namespace Boundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g₁ : E → ℝ} {x : E}

theorem soft_sequence (J : E → E) {U K : Set E} (ho : IsOpen U) (hk : IsClosed K)
    {t q : E → ℝ} (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (ht : ∀ x ∈ U, ContDiffAt ℝ ∞ t x)
    (hq : ContDiff ℝ ∞ q) {B : ℝ} (hb : ∀ x ∈ U, -B ≤ f x) (hp : ∀ x ∈ U, 0 ≤ t x)
    (he : ∀ x ∈ U, x ∉ K → q x + 1 ≤ -B)
    (hl : ∀ x ∈ K, x ∉ U → Tendsto t (𝓝[U] x) atTop)
    (h₁ : ∀ x ∈ U, ∀ u, planeTrace f u (J u) x ≤ 0)
    (h₂ : ∀ x ∈ U, ∀ u, planeTrace t u (J u) x = 0)
    (h₃ : ∀ x ∈ K, ∀ u, planeTrace q u (J u) x ≤ 0) :
    ∃ (a : ℕ → E → ℝ) (b : E → ℝ),
      (∀ j, ContDiff ℝ ∞ (a j)) ∧ ContDiff ℝ ∞ b ∧
      (∀ j, tsupport (a j - b) ⊆ K) ∧
      (∀ j, ∀ x ∈ K, ∀ u, planeTrace (a j) u (J u) x ≤ 0) ∧
      ∀ x ∈ U, f x < q x → ∀ᶠ j in atTop, ∀ u,
        planeTrace (a j) u (J u) x = planeTrace f u (J u) x := by
  let c := fun j : ℕ => ((j : ℝ) + 1)⁻¹
  have hc (j : ℕ) : 0 < c j := by unfold c; positivity
  have hlim : Tendsto c atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  let r (j : ℕ) (z : E) := f z + c j * t z
  have hr (j : ℕ) (z : E) (hz : z ∈ U) : ContDiffAt ℝ ∞ (r j) z :=
    (hf z hz).add (contDiffAt_const.mul (ht z hz))
  have ha (j : ℕ) (y : E) (hy : y ∉ K) :
      ∀ᶠ z in 𝓝 y, z ∈ U → q z + 1 ≤ r j z :=
    outside_compare (hc j) hk hb hp he hy
  have hv (j : ℕ) (y : E) (hy : y ∉ U) :
      ∀ᶠ z in 𝓝 y, z ∈ U → q z + 1 ≤ r j z := by
    by_cases h : y ∈ K
    · exact pole_compare (hc j) hb hq.continuous.continuousAt (hl y h hy)
    exact ha j y h
  refine ⟨fun j => softPatch U (r j) q, fun y => q y + (1 - ramp 1),
    fun j => soft_global ho (hr j) hq (hv j), hq.add contDiff_const,
    fun j => soft_support (ha j),?_,?_⟩
  · intro j y hy u
    apply soft_nonpositive ho (hr j) hq (hv j) _ _ _ (h₃ y hy u)
    intro hu
    unfold r
    rw [planeTrace_add (hf _ hu) (ht _ hu),h₂ _ hu,mul_zero,add_zero]
    exact h₁ _ hu u
  intro z hz hz'
  filter_upwards [soft_eventual hlim ho hz (hf _ hz) (ht _ hz) hq.contDiffAt hz'] with j hj u
  rw [planeTrace_congr hj,planeTrace_add (hf _ hz) (ht _ hz),h₂ _ hz,mul_zero,add_zero]

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
