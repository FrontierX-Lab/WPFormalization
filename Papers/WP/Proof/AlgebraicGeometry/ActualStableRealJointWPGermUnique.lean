import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRatioNeighbourhood

/-! Germ uniqueness in all deformation directions follows from vertical curvature alone. -/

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


variable (hk : ∀ i j, (K.change i j).coord = (S.disk i).small.change (S.disk j).small)
  (ha : ∀ i j z, z ∈ (K.change i j).coord.source →
    ∀ᶠ p in 𝓝 (x, z), φ i p - ψ i p = φ j ((K.change i j).F p) - ψ j ((K.change i j).F p))

local notation "D" i => S.disk i
local notation "ρ" i => Disk.r (S.disk i) / 4

include hk ha in
theorem metric_germ (hf : ∀ i, ContDiff ℝ ∞ (φ i)) (hg : ∀ i, ContDiff ℝ ∞ (ψ i))
    (h₁ : ∀ i z, locus K i z → Equation Z₀ (asComplex (φ i)) (x, z))
    (h₂ : ∀ i z, locus K i z → Equation Z₀ (asComplex (ψ i)) (x, z))
    (i : Fin S.size) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (D i).small.r) :
    φ i =ᶠ[𝓝 (x, z)] ψ i := by
  have hc : ∀ᶠ y in 𝓝 x, ∀ l, ∀ w ∈ closedBall (0 : ℂ) (ρ l), φ l (y, w) = ψ l (y, w) := by
    apply disk_comparison (fun j => ρ j) hf hg
    intro l w hw
    have ht := quarter_small S l hw
    have hu := small_locus S hk l ht
    exact (h₁ l w hu).near.and ((h₂ l w hu).near.and (ratio_near S hk ha l ht))
  filter_upwards [ratio_near S hk ha i hz, (continuous_fst.tendsto (x, z)).eventually hc]
    with p hp hq
  obtain ⟨j, w, hw, he⟩ := hp
  rw [hq j w (ball_subset_closedBall hw), sub_self] at he
  exact sub_eq_zero.mp he

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
