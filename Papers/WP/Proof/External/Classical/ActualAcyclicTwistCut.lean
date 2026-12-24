import Papers.WP.Proof.External.Classical.ActualAcyclicRestriction

/-! A fixed twist on the ambient scheme suffices at each finite row. -/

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


def flagRanks (q : W ⟶ Spec (CommRingCat.of K)) (P L M : W.Modules)
    (t : T ⟶ W) (n b c : ℕ) : ℝ := hilbert q P ((grid L M b c).obj (directUnit t)) n

def Window (q : W ⟶ Spec (CommRingCat.of K)) (P L M : W.Modules)
    (t : T ⟶ W) (n d : ℕ) : Prop :=
  ∀ b c : ℕ, b + c ≤ d →
    Clear q ((powerStep P n).obj ((grid L M b c).obj (directUnit t))) (b + c)

theorem Window.cut (h : Window q P L M t n (d + 1)) (hp : HasUnitFrames P)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M) [IsClosedImmersion t]
    (i : R ⟶ T) [IsClosedImmersion i] {b c x y : ℕ} (hbc : b + c ≤ d)
    (hxy : x + y = b + c + 1)
    (e : (grid L M b c).obj ((Scheme.Modules.pushforward t).obj (ideal i)) ≅
      (grid L M x y).obj (directUnit t)) :
    Clear q ((powerStep P n).obj ((grid L M b c).obj (directUnit (i ≫ t)))) (b + c) ∧
      flagRanks q P L M (i ≫ t) n b c =
        flagRanks q P L M t n b c - flagRanks q P L M t n x y := by
  have hf := (h x y (by omega)).iso ((powerStep P n).mapIso e.symm)
  rw [hxy] at hf
  have hg := h b c (by omega)
  have hs := grid_sequence hl hm b c (image_sequence t (closed_ideal_sequence i))
  let a := (grid L M b c).mapIso ((Scheme.Modules.pushforwardComp i t).app (unit R))
  constructor
  · obtain ⟨O, ho, _, ⟨u⟩⟩ := hp.affine_cover
    obtain ⟨f, g, w, hw⟩ := hs
    let S := ShortComplex.mk f g w
    exact (hf.quotient hg ⟨_, _, (S.map (powerStep P n)).zero,
      powerStep_shortExact P O ho u n S hw⟩).iso ((powerStep P n).mapIso a)
  · have hr := hilbert_difference q hp hs n hg.finite (hf.vanish 0 (by omega))
    rw [hilbert_iso q P e] at hr
    exact (congrFun (hilbert_iso q P a.symm) n).trans hr

theorem ideal_step {D : W.Modules} (hd : HasUnitFrames D) {i : R ⟶ T}
    (e : (Scheme.Modules.pullback t).obj D ≅ ideal i) :
    Nonempty ((Scheme.Modules.pushforward t).obj (ideal i) ≅
      (lineStep D).obj (directUnit t)) := by
  obtain ⟨O, ho, _, ⟨u⟩⟩ := (hd.pullback t).affine_cover
  let a := e.symm ≪≫ lineDoubleDualIso _ O u ho
  exact ⟨(Scheme.Modules.pushforward t).mapIso a ≪≫ (stepProjection t (unit T) hd).some.symm⟩

theorem flagRanks_id (q : W ⟶ Spec (CommRingCat.of K)) (P L M : W.Modules) (n : ℕ) :
    flagRanks q P L M (𝟙 W) n = ranks q P L M n := by
  funext b c
  exact congrFun (hilbert_iso q P ((grid L M b c).mapIso
    ((Scheme.Modules.pushforwardId W).app (unit W)))) n

end Bivariate
end WP.NefFoundations
