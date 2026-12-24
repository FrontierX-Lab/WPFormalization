import Papers.WP.Proof.Spectral.Joint.SpectralFamily

/-! A countable dense set in the actual graph, with Borel matrix coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Task2.CriticalMoving.Joint

open Set WP.V5.Local.Representation

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {group : Ω → SurfaceGroup}

/-- The two coordinates record the actual function and its Laplacian. -/
structure MeasurableCore (F : LiftedFamily group) where
  sample : ∀ X : Ω, ℕ → ActualOperator.H (F.lift X).group × ActualOperator.H (F.lift X).group
  closure_eq : ∀ X : Ω, closure (Set.range (sample X)) =
    (↑(ActualOperator.closedDifferentialGraph (F.lift X).group) : Set _)
  gram : ∀ i j : ℕ, ∀ a b : Bool, Measurable (fun X =>
    inner ℂ (if a then (sample X i).1 else (sample X i).2)
      (if b then (sample X j).1 else (sample X j).2))

end WP.V5.Task2.CriticalMoving.Joint
