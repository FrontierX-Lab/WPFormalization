import Papers.WP.Proof.External.Classical.ActualAcyclicTwistCut

/-! Finite windows propagate through the two actual Cartier systems. -/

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


variable [IsClosedImmersion t]

theorem Window.left (h : Window q P L M t n (d + 1)) (hp : HasUnitFrames P)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M) {i : R ⟶ T} [IsClosedImmersion i]
    (e : (Scheme.Modules.pullback t).obj L ≅ ideal i) :
    Window q P L M (i ≫ t) n d ∧ ∀ b c : ℕ, b + c ≤ d →
      diff (flagRanks q P L M (i ≫ t) n) b c = diff (flagRanks q P L M t n) (b + 1) c := by
  have hx (b c : ℕ) (hbc : b + c ≤ d) :=
    h.cut hp hl hm i (x := b + 1) (y := c) hbc (by omega)
      ((grid L M b c).mapIso (ideal_step hl e).some ≪≫ (grid_stepX L M (directUnit t) b c).some)
  refine ⟨fun b c hbc => (hx b c hbc).1, fun b c hbc => ?_⟩
  rw [← diff_stepX]
  exact diff_congr fun i j hi hj => (hx i j (by omega)).2

theorem Window.right (h : Window q P L M t n (d + 1)) (hp : HasUnitFrames P)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M) {i : R ⟶ T} [IsClosedImmersion i]
    (e : (Scheme.Modules.pullback t).obj M ≅ ideal i) :
    Window q P L M (i ≫ t) n d ∧ ∀ b c : ℕ, b + c ≤ d →
      diff (flagRanks q P L M (i ≫ t) n) b c = diff (flagRanks q P L M t n) b (c + 1) := by
  have hx (b c : ℕ) (hbc : b + c ≤ d) :=
    h.cut hp hl hm i (x := b) (y := c + 1) hbc (by omega)
      ((grid L M b c).mapIso (ideal_step hm e).some)
  refine ⟨fun b c hbc => (hx b c hbc).1, fun b c hbc => ?_⟩
  rw [← diff_stepY]
  exact diff_congr fun i j hi hj => (hx i j (by omega)).2

end Bivariate
end WP.NefFoundations
