import Papers.WP.Proof.External.Classical.ActualClosedModuleImageExact

/-! The grid twists the actual image sequence and has a line surjecting
onto every twisted image of the structure sheaf. -/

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

abbrev directUnit (f : T ⟶ W) : W.Modules :=
  (Scheme.Modules.pushforward f).obj (unit T)

def grid (L M : W.Modules) (b c : ℕ) : W.Modules ⥤ W.Modules :=
  powerStep M c ⋙ powerStep L b

theorem step_power_swap (L M F : W.Modules) (c : ℕ) :
    Nonempty ((powerStep M c).obj ((lineStep L).obj F) ≅
      (lineStep L).obj ((powerStep M c).obj F)) := by
  induction c generalizing F with
  | zero => exact ⟨Iso.refl _⟩
  | succ c ih =>
    exact ⟨(powerStep M c).mapIso (internalHomSwapIso (lineDual M) (lineDual L) F) ≪≫
      (ih _).some⟩

theorem grid_stepX (L M F : W.Modules) (b c : ℕ) :
    Nonempty ((grid L M b c).obj ((lineStep L).obj F) ≅
      (grid L M (b + 1) c).obj F) :=
  ⟨(powerStep L b).mapIso (step_power_swap L M F c).some⟩

theorem grid_sequence (hl : HasUnitFrames L) (hm : HasUnitFrames M) (b c : ℕ)
    {F G H : W.Modules} (h : RestrictionSequence F G H) :
    RestrictionSequence ((grid L M b c).obj F) ((grid L M b c).obj G)
      ((grid L M b c).obj H) := by
  obtain ⟨O, ho, _, ⟨e⟩⟩ := hl.affine_cover
  obtain ⟨P, hp, _, ⟨u⟩⟩ := hm.affine_cover
  obtain ⟨f, g, w, hs⟩ := h
  let S := ShortComplex.mk f g w
  let R := S.map (powerStep M c)
  exact ⟨_, _, (R.map (powerStep L b)).zero,
    powerStep_shortExact L O ho e b R (powerStep_shortExact M P hp u c S hs)⟩

/-- This bound on the middle term avoids any additivity requirement for
sequences of arbitrary infinite-rank modules. -/
def LineQuotient (G : W.Modules) : Prop :=
  ∃ F : W.Modules, HasUnitFrames F ∧ ∃ p : F ⟶ G, Epi p

theorem grid_quotient (hl : HasUnitFrames L) (hm : HasUnitFrames M) (b c : ℕ)
    (t : T ⟶ W) [IsClosedImmersion t] :
    LineQuotient ((grid L M b c).obj (directUnit t)) := by
  obtain ⟨_, g, _, hs⟩ := grid_sequence hl hm b c (closed_ideal_sequence t)
  exact ⟨_, hl.iterate (hm.iterate (hasUnitFrames_unit W) c) b, g, hs.epi_g⟩

end Bivariate
end WP.NefFoundations
