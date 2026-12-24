import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMovement
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiTwo

/-! Independent plane motions with separated supports. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.Cohomology Physical Pieces
namespace Sphere


open WP.Analysis.PlanarRegularity.Beltrami

theorem local_displacement {a b : ℂ} (h₀ : a ≠ 0) (h₁ : a ≠ 1) (hab : a ≠ b) :
    ∃ φ : ℂ → ℂ, HasCompactSupport φ ∧ ContDiff ℝ 1 φ ∧
      φ =ᶠ[𝓝 0] 0 ∧ φ =ᶠ[𝓝 1] 0 ∧ φ =ᶠ[𝓝 a] 1 ∧
      (∀ z, dist a b / 2 ≤ dist z a → φ =ᶠ[𝓝 z] 0) ∧
      ∀ᶠ t : ℂ in 𝓝 0, ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = z + t * φ z := by
  let R := min (min (dist 0 a) (dist 1 a)) (dist a b / 2)
  have hr : 0 < R := lt_min (lt_min (dist_pos.mpr h₀.symm) (dist_pos.mpr h₁.symm))
    (half_pos (dist_pos.mpr hab))
  let χ : ContDiffBump a :=
    ⟨R / 2 / 2, R / 2, half_pos (half_pos hr), half_lt_self (half_pos hr)⟩
  let φ := fun z => (χ z : ℂ)
  have hu (x : ℂ) (hx : R ≤ dist x a) : φ =ᶠ[𝓝 x] 0 := by
    have h : χ.rOut < dist x a := lt_of_lt_of_le (half_lt_self hr) hx
    filter_upwards [(continuous_id.dist (continuous_const (y := a))).continuousAt.eventually
      (lt_mem_nhds h)] with z hz
    exact congrArg Complex.ofReal (χ.zero_of_le_dist (le_of_lt hz)) |>.trans Complex.ofReal_zero
  have hs : HasCompactSupport φ :=
    χ.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  refine ⟨φ, hs, Complex.ofRealCLM.contDiff.comp χ.contDiff,
    hu 0 ((min_le_left _ _).trans (min_le_left _ _)),
    hu 1 ((min_le_left _ _).trans (min_le_right _ _)), ?_,
    fun z hz => hu z ((min_le_right _ _).trans hz), ?_⟩
  · filter_upwards [closedBall_mem_nhds a χ.rIn_pos] with z hz
    exact congrArg Complex.ofReal (χ.one_of_mem_closedBall hz) |>.trans Complex.ofReal_one
  filter_upwards [bump_shift χ] with t ht
  obtain ⟨e, he⟩ := ht
  exact ⟨e, fun z => by rw [he, Complex.real_smul, mul_comm t]⟩

theorem disjoint_motion {φ ψ : ℂ → ℂ} {t u : ℂ}
    (hs : ∀ w, φ =ᶠ[𝓝 w] 0 ∨ ψ =ᶠ[𝓝 w] 0)
    (ht : ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = z + t * φ z)
    (hu : ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = z + u * ψ z) :
    ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = z + patches φ ψ t u z := by
  obtain ⟨e, he⟩ := ht
  obtain ⟨f, hf⟩ := hu
  refine ⟨e.trans f, fun z => ?_⟩
  have hfix {z : ℂ} (h : φ =ᶠ[𝓝 z] 0) : e z = z := by
    simp [he, h.self_of_nhds]
  have hh : ψ (e z) = ψ z := by
    rcases hs z with h | h
    · rw [hfix h]
    rcases hs (e z) with k | k
    · rw [e.injective (hfix k)]
    exact k.self_of_nhds.trans h.self_of_nhds.symm
  rw [Homeomorph.trans_apply, hf, hh, he, patches, add_assoc]

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
