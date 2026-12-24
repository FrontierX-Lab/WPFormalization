import Papers.WP.Proof.External.Classical.ActualAcyclicTwistRestriction

/-! An arbitrary Cartier chain computes every remaining mixed number. -/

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


theorem Window.follow (h : Window q P L M (𝟙 W) n d) (hp : HasUnitFrames P)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    {a b e : ℕ} (f : TwoLineFlag L M a b t) (he : a + b + e = d) :
    Window q P L M t n e ∧ ∀ x y : ℕ, x + y ≤ e →
      diff (flagRanks q P L M t n) x y = diff (ranks q P L M n) (a + x) (b + y) := by
  induction f generalizing e with
  | nil =>
    have hh : e = d := by omega
    subst e
    exact ⟨h, fun x y _ => by rw [flagRanks_id, zero_add, zero_add]⟩
  | left t i f hi _ de ih =>
    let _ := f.flag.isClosedImmersion
    obtain ⟨h', r⟩ := ih (e := e + 1) (by omega)
    obtain ⟨hc, hdiff⟩ := h'.left hp hl hm de.some
    refine ⟨hc, fun x y hxy => ?_⟩
    rw [hdiff x y hxy, r (x + 1) y (by omega)]
    congr 1
    omega
  | right t i f hi _ de ih =>
    let _ := f.flag.isClosedImmersion
    obtain ⟨h', r⟩ := ih (e := e + 1) (by omega)
    obtain ⟨hc, hdiff⟩ := h'.right hp hl hm de.some
    refine ⟨hc, fun x y hxy => ?_⟩
    rw [hdiff x y hxy, r x (y + 1) (by omega)]
    congr 1
    omega

theorem Window.terminal (h : Window q P L M (𝟙 W) n d) (hp : HasUnitFrames P)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    {a b : ℕ} (f : TwoLineFlag L M a b t) (he : a + b = d) [IsFinite (t ≫ q)] :
    ((t ≫ q).finrank default : ℝ) = diff (ranks q P L M n) a b := by
  let _ := f.flag.isClosedImmersion
  have hh := (h.follow hp hl hm f (e := 0) (by omega)).2 0 0 le_rfl
  rw [Nat.add_zero, Nat.add_zero] at hh
  exact (hilbert_point q hp t n).symm.trans hh

end Bivariate
end WP.NefFoundations
