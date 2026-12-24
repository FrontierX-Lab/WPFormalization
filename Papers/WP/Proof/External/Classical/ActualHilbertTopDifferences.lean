import Papers.WP.Proof.External.Classical.ActualHilbertRestriction

/-! Top differences of the table agree with eventual constants of the
differences of ranks. The arbitrary extension cancels from the comparison. -/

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


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

namespace Bivariate
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

def ranks (q : W ⟶ Spec (CommRingCat.of K)) (P L M : W.Modules) (n b c : ℕ) : ℝ :=
  hilbert q P ((grid L M b c).obj (unit W)) n

namespace Tail

variable (J : Tail)

def reduce (f : ℕ → ℕ → ℕ → ℝ) (b c : ℕ) : ℝ := J.map fun n => f n b c

theorem reduce_stepX (f : ℕ → ℕ → ℕ → ℝ) :
    stepX (J.reduce f) = J.reduce (fun n => stepX (f n)) := by
  funext b c
  change J.map (fun n => f n b c) - J.map (fun n => f n (b + 1) c) = _
  rw [← map_sub]
  rfl

theorem reduce_stepY (f : ℕ → ℕ → ℕ → ℝ) :
    stepY (J.reduce f) = J.reduce (fun n => stepY (f n)) := by
  funext b c
  change J.map (fun n => f n b c) - J.map (fun n => f n b (c + 1)) = _
  rw [← map_sub]
  rfl

theorem diff_reduce (f : ℕ → ℕ → ℕ → ℝ) (b c : ℕ) :
    diff (J.reduce f) b c = J.map (fun n => diff (f n) b c) := by
  induction b generalizing f with
  | zero =>
    induction c generalizing f with
    | zero => rfl
    | succ c ih =>
      rw [← diff_stepY, J.reduce_stepY, ih]
      simp only [diff_stepY]
  | succ b ih =>
    rw [← diff_stepX, J.reduce_stepX, ih]
    simp only [diff_stepX]

theorem table_id (q : W ⟶ Spec (CommRingCat.of K)) (P L M : W.Modules) :
    J.table q P L M (𝟙 W) = J.reduce (ranks q P L M) := by
  funext b c
  exact J.iso q P ((grid L M b c).mapIso ((Scheme.Modules.pushforwardId W).app (unit W)))

theorem top_value {P : W.Modules} {b c : ℕ} {v : ℝ}
    (hv : ∀ᶠ n : ℕ in Filter.atTop, diff (ranks q P L M n) b c = v) :
    diff (J.table q P L M (𝟙 W)) b c = v := by
  rw [J.table_id, J.diff_reduce]
  exact J.constant hv

end Tail
end Bivariate
end WP.NefFoundations
