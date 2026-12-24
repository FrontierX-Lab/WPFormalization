import Papers.WP.Proof.Local.GenuineCutModuli.OriginalClosedBoundedPants
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCuspedBoundedPants

/-! The actual complete finite-area surfaces share a quantitative pants
cut depending only on their area and physical cut rank. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open CompleteFiniteType PrimitiveAxisBridge WP.Geometry.HyperbolicCusps WP.V5.Local.Statements

/-- One bound covers both the original closed and the original cusped
physical surface, retaining the native primitive classes. -/
theorem exists_actual_complete_bounded_pants_cut
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {n : ℕ} (hf : OrbitSurface.area Γ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Γ) :
    let r := pantsDimension (completeBorderedGeometry Γ hf).genus n
    let A := (OrbitSurface.area Γ univ).toReal
    ∃ F : Finset (Classes.Primitive Γ), F.card = r ∧
      (∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
        (Ico 0 (Classes.length Γ c))) ∧
      (∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d)) ∧
      ∀ c ∈ F, Classes.length Γ c ≤ (8 : ℝ)^r *
        (A + max 0 (max (2 * (A + 1)) (2 * Real.arcosh (2 + A / (2 * Real.pi))))) := by
  cases n with
  | zero =>
    intro r A
    obtain ⟨F,hF,hS,hD,hL⟩ := exists_actual_original_closed_bounded_pants_cut Γ hf β
    refine ⟨F,hF,hS,hD,fun c hc => (hL c hc).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (max_le_max_left _ (le_max_right _ _)) _) (by positivity)
  | succ n =>
    intro r A
    obtain ⟨F,hF,hS,hD,hL⟩ := exists_actual_original_cusped_bounded_pants_cut Γ hf β (β 0)
    refine ⟨F,hF,hS,hD,fun c hc => (hL c hc).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (max_le_max_left _ (le_max_left _ _)) _) (by positivity)

end WP.Geometry.HyperbolicModel.FiniteCut
