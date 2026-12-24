import Papers.WP.Proof.External.Classical.ActualGradedSectionChains

/-! A doubly increasing family of subspaces stabilizes in the first
coordinate uniformly in the second, by the diagonal and a finite strip. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]


theorem stabilize_strip {α : Type*} [PartialOrder α] {P : α → Prop}
    (h : ∀ f : ℕ → α, Monotone f → (∀ n, P (f n)) → ∃ i, ∀ j, i ≤ j → f i = f j)
    (g : ℕ → ℕ → α) (h₁ : Monotone g) (h₂ : ∀ n, Monotone (g n)) (hg : ∀ n k, P (g n k)) :
    ∃ i, ∀ j, i ≤ j → ∀ k, g i k = g j k := by
  have hd : Monotone (fun n => g n n) :=
    fun a b hab => (h₁ hab a).trans (h₂ b hab)
  obtain ⟨N, hN⟩ := h _ hd (fun n => hg n n)
  choose B hB using fun k => h (fun n => g n k) (fun _ _ h => h₁ h k) (fun n => hg n k)
  let A := max N ((Finset.range N).sup B)
  have ha : N ≤ A := le_max_left _ _
  refine ⟨A, fun j hj k => ?_⟩
  by_cases hk : N ≤ k
  · apply le_antisymm (h₁ hj k)
    have hh : g N N = g (max j k) (max j k) := hN _ (hk.trans (le_max_right _ _))
    exact calc
      g j k ≤ g (max j k) (max j k) :=
        (h₁ (le_max_left _ _) k).trans (h₂ _ (le_max_right _ _))
      _ = g N N := hh.symm
      _ ≤ g A k := (h₁ ha N).trans (h₂ _ hk)
  · have hb : B k ≤ A := (Finset.le_sup (f := B) (Finset.mem_range.mpr
      (Nat.lt_of_not_ge hk))).trans (le_max_right _ _)
    exact (hB k _ hb).symm.trans (hB k _ (hb.trans hj))

theorem finite_strip {V : ModuleCat.{0} K} [Module.Finite K V] (g : ℕ → ℕ → Submodule K V)
    (h₁ : Monotone g) (h₂ : ∀ n, Monotone (g n)) :
    ∃ i, ∀ j, i ≤ j → ∀ k, g i k = g j k :=
  stabilize_strip (P := fun _ => True)
    (fun f hf _ => monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨f, hf⟩)
    g h₁ h₂ (fun _ _ => trivial)

end GradedSections
end WP.NefFoundations
