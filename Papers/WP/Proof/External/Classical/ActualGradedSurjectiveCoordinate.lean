import Papers.WP.Proof.External.Classical.ActualGradedEventualSurjection

/-! The finite-support base case needs one coordinate acting surjectively
and finite-dimensionality in degree zero. -/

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

namespace System

variable {V U : System K ι}


theorem chain_of_onto [Module.Finite K (V.obj 0)] (i : ι)
    (hi : ∀ n, Function.Surjective (V.step n i)) : V.ChainCondition := by
  intro D hd hs
  let G (j k : ℕ) := (V.divide i)^[k] (D j)
  have h₁ : Monotone G := fun _ _ h k => (V.divide_mono i).iterate k (hd h)
  have h₂ : ∀ j, Monotone (G j) := fun j => (hs j).iterate_mono i
  obtain ⟨a, ha⟩ := finite_strip (V := V.obj 0) (fun j k => G j k 0)
    (fun _ _ h k => h₁ h k 0) (fun j _ _ h => h₂ j h 0)
  refine ⟨a, fun b hb => le_antisymm (hd hb) ?_⟩
  have hh (n k : ℕ) : G b k n ≤ G a k n := by
    induction n generalizing k with
    | zero => exact (ha b hb k).ge
    | succ n ih =>
      intro v hv
      obtain ⟨w, rfl⟩ := hi n v
      have hw : w ∈ G b (k + 1) n := by
        unfold G
        rw [Function.iterate_succ_apply']
        exact hv
      have hu := ih (k + 1) hw
      unfold G at hu
      rw [Function.iterate_succ_apply'] at hu
      exact hu
  exact fun n => hh n 0

end System
end GradedSections
end WP.NefFoundations
