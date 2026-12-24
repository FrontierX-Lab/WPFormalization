import Papers.WP.Proof.External.Classical.ActualHilbertDisjointCuts

/-! Build an integral two-line flag starting from the nonzero middle
coefficient of the fixed rank table. -/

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

variable {t : T ⟶ W} {R : Scheme.{0}} {n : ℕ}


variable [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]

theorem Window.integral_flag (h : Window q P L M (𝟙 W) n d) (hp : HasUnitFrames P)
    (hl : HasGeneratedCharts q L) (hm : HasGeneratedCharts q M)
    (hW : topologicalKrullDim W ≤ ↑d)
    (a b x y : ℕ) (he : a + b + (x + y + 2) = d)
    (hn : diff (ranks q P L M n) (a + (x + 1)) (b + (y + 1)) ≠ 0) :
    ∃ (T : Scheme.{0}) (t : T ⟶ W), TwoLineFlag L M a b t ∧ IsIntegral T ∧
      topologicalKrullDim T ≤ ((x + y + 2 : ℕ) : WithBot ℕ∞) := by
  have above {a b x y : ℕ} {T : Scheme.{0}} {t : T ⟶ W} [IsIntegral T]
      (f : TwoLineFlag L M a b t) (he : a + b + (x + y + 2) = d)
      (hn : diff (ranks q P L M n) (a + (x + 1)) (b + (y + 1)) ≠ 0) :
      1 < topologicalKrullDim T := by
    let _ := f.flag.isClosedImmersion
    obtain ⟨hc, hr⟩ := h.follow hp hl.cover.frames hm.cover.frames f he
    apply hc.above_curve hp hl.cover hm.cover (x := x) (y := y) le_rfl
    rw [hr _ _ (by omega)]
    exact hn
  induction a generalizing x y with
  | zero =>
    induction b generalizing x y with
    | zero =>
      have hh : x + y + 2 = d := by omega
      exact ⟨W, 𝟙 W, .nil, inferInstance, by rw [hh]; exact hW⟩
    | succ b ih =>
      have hn' : diff (ranks q P L M n) (0 + (x + 1)) (b + (y + 1 + 1)) ≠ 0 := by
        rw [show b + (y + 1 + 1) = b + 1 + (y + 1) by omega]
        exact hn
      have he' : 0 + b + (x + (y + 1) + 2) = d := by omega
      obtain ⟨T, t, f, hi, ht⟩ := ih x (y + 1) he' hn'
      let _ := f.flag.isClosedImmersion
      have ht' := above f he' hn'
      rw [show x + (y + 1) + 2 = x + y + 2 + 1 by omega] at ht
      obtain ⟨R, i, hr, hc, heq, e, hd⟩ :=
        IntegralSectionsAboveCurve.cut hm.integral_sections (q := q) (t := t) ht' ht
      exact ⟨R, i ≫ t, .right t i f hc heq e, hr, hd⟩
  | succ a ih =>
    have hn' : diff (ranks q P L M n) (a + (x + 1 + 1)) (b + (y + 1)) ≠ 0 := by
      rw [show a + (x + 1 + 1) = a + 1 + (x + 1) by omega]
      exact hn
    have he' : a + b + (x + 1 + y + 2) = d := by omega
    obtain ⟨T, t, f, hi, ht⟩ := ih (x + 1) y he' hn'
    let _ := f.flag.isClosedImmersion
    have ht' := above f he' hn'
    rw [show x + 1 + y + 2 = x + y + 2 + 1 by omega] at ht
    obtain ⟨R, i, hr, hc, heq, e, hd⟩ :=
      IntegralSectionsAboveCurve.cut hl.integral_sections (q := q) (t := t) ht' ht
    exact ⟨R, i ≫ t, .left t i f hc heq e, hr, hd⟩

end Bivariate
end WP.NefFoundations
