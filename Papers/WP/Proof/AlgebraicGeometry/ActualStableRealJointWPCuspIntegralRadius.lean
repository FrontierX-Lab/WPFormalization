import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspDensityControl

/-! All base derivatives commute with integration on every smaller closed disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s

open MeasureTheory
open scoped Real

variable {m l : ℂ → ℝ} {n : ℕ}
local notation "U" => ball a r

variable [FiniteDimensional ℝ E] {P : E × ℂ → ℝ}
local notation "o" => (a, (0 : ℂ))

theorem integral_radius {t : ℝ} (ht : 0 < t) (hu : Regular a t t u)
    (hc : ∀ y ∈ ball a t, CompleteDisk t (fun z => u (y, z)))
    (hp : ∀ p ∈ closedBall (o) t, ContDiffAt ℝ ∞ P p)
    (he : ∀ p ∈ closedBall (o) t, p.2 ≠ 0 → v =ᶠ[𝓝 p] verticalLog u + P) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ R → ∀ W χ : E × ℂ → ℝ,
      (∀ p ∈ closedBall (o) r, ContDiffAt ℝ ∞ W p) →
      (∀ p ∈ closedBall (o) r, ContDiffAt ℝ ∞ χ p) →
      let F := fun p => χ p * (v p * (W p + Real.exp (u p) / π))
      let m := logControl (fun z => u (a, z)) * areaControl (fun z => u (a, z))
      IntegrableOn m (D r) ∧ ContDiffOn ℝ ∞ (diskPush r F) (ball a r) ∧
      ∀ bs : List E, Estimate a r m (iteratedBase bs F) ∧
        ∀ y ∈ ball a r, IntegrableOn (fun z => iteratedBase bs F (y, z)) (D r) ∧
          iteratedDirection bs (diskPush r F) y = diskPush r (iteratedBase bs F) y := by
  obtain ⟨R, hR, hR', hi⟩ := joint_integrable ht (hc _ (mem_ball_self ht))
  refine ⟨R, hR, ?_⟩
  intro r hr hr' W χ hw hχ
  have hrt := hr'.trans hR'
  obtain ⟨hu', hc'⟩ := closed_radii hrt hu hc
  have hp' := fun p (hq : p ∈ closedBall (o) r) => hp p (closedBall_subset_closedBall hrt hq)
  have he' (y : E) (hy : y ∈ ball a r) (z : ℂ) (hz : z ∈ D r) (hn : z ≠ 0) :
      v =ᶠ[𝓝 (y, z)] verticalLog u + P := by
    refine he _ ?_ hn
    rw [mem_closedBall, Prod.dist_eq]
    exact (max_le (mem_ball.mp hy).le (mem_closedBall.mp hz)).trans hrt
  have h := front_control hr hu' hc' hp' he' hw hχ
  have h' := hi.mono_set (closedBall_subset_closedBall hr')
  refine ⟨h', disk_smooth h h', ?_⟩
  intro bs
  have hb := Envelope.iterate (n := 0) bs (h (0 + bs.length))
  exact ⟨hb.estimate, fun y hy => ⟨hb.integrable h' hy, disk_iterated h h' bs hy⟩⟩

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
