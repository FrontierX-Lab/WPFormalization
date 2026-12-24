import Papers.WP.Proof.External.Classical.ActualMixedPowerComparison

/-! Graded section spaces and saturation by one homogeneous coordinate.
All actions have degree one and commute pairwise. -/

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


structure System (K ι : Type) [Field K] where
  obj : ℕ → ModuleCat.{0} K
  step : ∀ n, ι → obj n →ₗ[K] obj (n + 1)
  comm : ∀ n i j v, step (n + 1) i (step n j v) = step (n + 1) j (step n i v)

namespace System

variable (V : System K ι)

abbrev Pieces := ∀ n, Submodule K (V.obj n)

def Invariant (D : V.Pieces) : Prop :=
  ∀ (n : ℕ) (i : ι) {v : V.obj n}, v ∈ D n → V.step n i v ∈ D (n + 1)

def ChainCondition : Prop :=
  ∀ D : ℕ → V.Pieces, Monotone D → (∀ i, V.Invariant (D i)) →
    ∃ k, ∀ j, k ≤ j → D k = D j

def divide (i : ι) (D : V.Pieces) : V.Pieces :=
  fun n => (D (n + 1)).comap (V.step n i)

theorem divide_mono (i : ι) : Monotone (V.divide i) :=
  fun _ _ h n => Submodule.comap_mono (h (n + 1))

variable {V} {D : V.Pieces}

theorem Invariant.le_divide (h : V.Invariant D) (i : ι) : D ≤ V.divide i D :=
  fun n _ hv => h n i hv

theorem Invariant.divide (h : V.Invariant D) (i : ι) : V.Invariant (V.divide i D) := by
  intro n j v hv
  change V.step (n + 1) i (V.step n j v) ∈ D (n + 1 + 1)
  rw [V.comm]
  exact h _ _ hv

theorem Invariant.iterate (h : V.Invariant D) (i : ι) (k : ℕ) :
    V.Invariant ((V.divide i)^[k] D) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.divide i

theorem Invariant.iterate_mono (h : V.Invariant D) (i : ι) :
    Monotone (fun k : ℕ => (V.divide i)^[k] D) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Function.iterate_succ_apply']
  exact (h.iterate i k).le_divide i

end System
end GradedSections
end WP.NefFoundations
