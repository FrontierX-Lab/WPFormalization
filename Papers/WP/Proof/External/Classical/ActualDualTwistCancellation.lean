import Papers.WP.Proof.External.Classical.ActualPrimitiveCofinalCuts

/-! With the second line's dual as the positive twist, every grid entry
reduces to a positive twist of a power of the first inverse line. -/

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

open Filter
variable {P F G H : W.Modules} {d : ℕ}

variable {I : A →ₗ[ℝ] ℝ} {x y z : A} {a : ℝ} {J : ℕ → A →ₗ[ℝ] ℝ}


theorem dual_cancel (hm : HasUnitFrames M) (F : W.Modules) (c : ℕ) :
    Nonempty ((powerStep (lineDual M) c).obj ((powerStep M c).obj F) ≅ F) := by
  induction c generalizing F with
  | zero => exact ⟨Iso.refl _⟩
  | succ c ih =>
    obtain ⟨O, ho, _, ⟨e⟩⟩ := hm.dual.affine_cover
    let u := (step_power_swap (lineDual M) M ((lineStep M).obj F) c).some
    let v := (powerStep M c).mapIso (lineTwist_cancel (lineDual M) O ho e F)
    exact ⟨(powerStep (lineDual M) c).mapIso (u.symm ≪≫ v) ≪≫ (ih F).some⟩

theorem dual_grid (hm : HasUnitFrames M) (L : W.Modules) {n c : ℕ} (hc : c ≤ n) (b : ℕ) :
    Nonempty ((powerStep (lineDual M) n).obj ((grid L M b c).obj (unit W)) ≅
      (powerStep (lineDual M) (n - c)).obj ((powerStep L b).obj (unit W))) := by
  have he := power_combine (lineDual M) ((grid L M b c).obj (unit W)) (n - c) c
  rw [Nat.sub_add_cancel hc] at he
  rw [← he]
  let u := (powerStep (lineDual M) c).mapIso (powers_comm L M (unit W) b c).some
  exact ⟨(powerStep (lineDual M) (n - c)).mapIso (u ≪≫
    (dual_cancel hm ((powerStep L b).obj (unit W)) c).some)⟩

theorem eventually_shift {p : ℕ → Prop} (h : ∀ᶠ n : ℕ in atTop, p n) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, c ≤ n ∧ p (n - c) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (N + c)] with n hn
  exact ⟨by omega, hN _ (by omega)⟩

end Bivariate
end WP.NefFoundations
