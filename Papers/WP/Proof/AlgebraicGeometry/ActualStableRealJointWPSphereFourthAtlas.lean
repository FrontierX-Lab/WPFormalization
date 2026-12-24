import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFourthInverse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFourthRatio

/-! Lift a labeled configuration to the original atlas by its fourth coordinate. -/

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

def normalizedFourth (a : Fin 3 → ℂ) := (a 1 - a 2) / (a 1 - a 0)

theorem normalized_realize (a : Fin 3 → ℂ) (ha : Function.Injective a) :
    ∃ (F : C₄) (_ : Smooth F.prestable.projection) (K : K₄ F),
      (∀ j : Fin 3, K (marked h₄ j.castSucc) = L₃ (a j)) ∧ K (marked h₄ (Fin.last 3)) = p∞ ∧
        marked h₄ (3 : Fin 4) = loc h₄ F false (normalizedFourth a) := by
  let f : Fin 4 → P₃ := Fin.lastCases (motive := fun _ => P₃) p∞ (L₃ ∘ a)
  have hf : Function.Injective f := by
    intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact fun _ => rfl
    · intro h
      simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply] at h
      exact (loc_ne h₃ B _ h.symm).elim
    · intro h
      simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply] at h
      exact (loc_ne h₃ B _ h).elim
    intro h
    simp only [f, Fin.lastCases_castSucc, Function.comp_apply] at h
    exact congrArg Fin.castSucc (ha (loc_injective h₃ B false h))
  obtain ⟨F, hs, K, hK⟩ := remark h₄ B f hf
  have he (j : Fin 3) : K (marked h₄ j.castSucc) = L₃ (a j) := by
    simp only [hK, f, Fin.lastCases_castSucc, Function.comp_apply]
  have hj : K (marked h₄ (Fin.last 3)) = p∞ := by
    simp only [hK, f, Fin.lastCases_last]
  refine ⟨F, hs, K, he, hj, ?_⟩
  obtain ⟨w, hw⟩ := finite_mark h₄ F 3 (by decide)
  have hw' := (mark_value h₄ F 3 w).mp hw
  have ht : K (loc h₄ F false w) = p∞ := by rw [← hw']; exact hj
  have h₀ : K (loc h₄ F false 0) = L₃ (a 0) := by rw [loc_zero]; exact he 0
  have h₁ : K (loc h₄ F false 1) = L₃ (a 1) := by rw [loc_one]; exact he 1
  have h₂ : K (loc h₄ F true 0) = L₃ (a 2) := by rw [loc_infty]; exact he 2
  have hu : w = normalizedFourth a := cross_ratio K ht h₂ h₀ h₁ (ha.ne (by decide))
  rwa [← hu]

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
