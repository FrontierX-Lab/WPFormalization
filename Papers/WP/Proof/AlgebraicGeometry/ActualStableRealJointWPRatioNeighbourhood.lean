import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPHyperbolicUnique
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDiskComparison

/-! A ratio invariant under family transitions can be read in an inner disk near every point. -/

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

theorem quarter_small (i : Fin S.size) :
    closedBall (0 : ℂ) (ρ i) ⊆ ball (0 : ℂ) (D i).small.r := by
  apply closedBall_subset_ball
  change (D i).r / 4 < (D i).r * (2 / 3)
  linarith [(D i).pos]

include hk ha in
theorem ratio_near (i : Fin S.size) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (D i).small.r) :
    ∀ᶠ p in 𝓝 (x, z), ∃ j, ∃ w ∈ ball (0 : ℂ) (ρ j),
      φ i p - ψ i p = φ j (p.1, w) - ψ j (p.1, w) := by
  obtain ⟨j, w, hw, he⟩ := S.covers
    ⟨(D i).small.point z, (D i).small.ground_eq (ball_subset_closedBall hz)⟩
  have hj := quarter_small S j (ball_subset_closedBall hw)
  have hu : z ∈ (K.change i j).coord.source := by
    rw [hk]
    exact ⟨hz, w, hj, he.symm⟩
  have hv : (K.change i j).coord z = w := by
    rw [hk]
    exact (D i).small.transfer_eq (D j).small hz hj he.symm
  have ht : Tendsto (K.change i j).F (𝓝 (x, z)) (𝓝 (x, w)) := by
    rw [← hv, ← (K.change i j).fibre z hu]
    exact ((K.change i j).smooth _ hu).self_of_nhds.continuousAt.tendsto
  filter_upwards [ha i j z hu, ((continuous_snd.tendsto (x, w)).comp ht).eventually
    (isOpen_ball.eventually_mem hw)] with p hp hq
  refine ⟨j, ((K.change i j).F p).2, hq, ?_⟩
  rw [hp, ← (K.change i j).fst p]

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
