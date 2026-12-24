import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFourthFamily

/-! Realize the circular motion of the four markings in the actual original atlas. -/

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

open SmoothCurves
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "C₄" => StableMarkedCurveFamily G₀ 0 4
local notation "V" => Model (WP.dimension 0 4)
variable (C : C₄) [Smooth C.prestable.projection]
    (D : C₄) [Smooth D.prestable.projection]
    (i : Index (families h₄))
local notation "Y" q:max => Pieces.curve (domains h₄) i q

variable (B : StableMarkedCurveFamily G₀ 0 3) [Smooth B.prestable.projection]
local notation "P₃" => Surface h₃ B
local notation "L₃" => loc h₃ B false
local notation "p∞" => loc h₃ B true 0
local notation "K₄" c:max => Surface h₄ c ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ P₃

theorem marked_circle_family (σ : Equiv.Perm (Fin 3)) (a : ℂ) (ha : 0 < ‖a‖) (ha' : ‖a‖ < 1) :
    ∃ (i : Index (families h₄)) (y : ℂ → V),
      AnalyticAt ℂ y a ∧ ∀ᶠ z in 𝓝 a,
      ∃ (_ : Smooth (Pieces.curve (domains h₄) i (y z)).prestable.projection)
        (_ : y z ∈ valid h₄ i) (K : K₄ (Pieces.curve (domains h₄) i (y z))),
        (∀ j : Fin 3, K (marked h₄ j.castSucc) = L₃ (![0, z, 2] (σ j))) ∧
          K (marked h₄ (Fin.last 3)) = p∞ := by
  let f : ℂ → Fin 3 → ℂ := fun z j => ![0, z, 2] (σ j)
  apply analytic_four B (f := f)
  · intro j
    unfold f
    generalize σ j = b
    fin_cases b
    · exact analyticAt_const
    · exact analyticAt_id
    exact analyticAt_const
  filter_upwards [continuous_norm.continuousAt.eventually (Ioo_mem_nhds ha ha')] with z hz
  have h₀ := norm_pos_iff.mp hz.1
  have h₂ : z ≠ 2 := by
    intro e
    have h : ‖z‖ < 1 := hz.2
    rw [e] at h
    norm_num at h
  have hi : Function.Injective (![0, z, 2] : Fin 3 → ℂ) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Ne.symm h₀, Ne.symm h₂, h₀, h₂]
  exact hi.comp σ.injective

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
