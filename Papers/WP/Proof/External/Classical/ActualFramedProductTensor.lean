import Papers.WP.Proof.External.Classical.ActualAmbientLeadingCuts

/-! Reassociate the action of a mixed inverse line by double duality
and the interchange isomorphism of internal Hom. -/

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


theorem frame_unit (hl : HasUnitFrames L) : Nonempty (L ≅ (lineStep L).obj (unit W)) := by
  obtain ⟨O, ho, _, ⟨e⟩⟩ := hl.affine_cover
  exact ⟨lineDoubleDualIso _ O e ho⟩

theorem frame_comm (hl : HasUnitFrames L) (hm : HasUnitFrames M) :
    Nonempty ((lineStep L).obj M ≅ (lineStep M).obj L) :=
  ⟨(lineStep L).mapIso (frame_unit hm).some ≪≫
    internalHomSwapIso (lineDual L) (lineDual M) (unit W) ≪≫
    (lineStep M).mapIso (frame_unit hl).some.symm⟩

theorem frame_grid (hl : HasUnitFrames L) (hm : HasUnitFrames M) (hf : HasUnitFrames F)
    (b c : ℕ) : Nonempty ((lineStep ((grid L M b c).obj (unit W))).obj F ≅
      (grid L M b c).obj F) := by
  have hg : HasUnitFrames ((grid L M b c).obj (unit W)) :=
    hl.iterate (hm.iterate (hasUnitFrames_unit W) c) b
  exact ⟨(frame_comm hg hf).some ≪≫
    (step_power_swap F L ((powerStep M c).obj (unit W)) b).some.symm ≪≫
    (powerStep L b).mapIso (step_power_swap F M (unit W) c).some.symm ≪≫
    (grid L M b c).mapIso (frame_unit hf).some.symm⟩

theorem power_combine (L F : W.Modules) (a b : ℕ) :
    (powerStep L a).obj ((powerStep L b).obj F) = (powerStep L (a + b)).obj F := by
  induction b generalizing F with
  | zero => rfl
  | succ b ih => exact ih _

theorem powers_comm (L M F : W.Modules) (a b : ℕ) :
    Nonempty ((powerStep L a).obj ((powerStep M b).obj F) ≅
      (powerStep M b).obj ((powerStep L a).obj F)) := by
  induction a generalizing F with
  | zero => exact ⟨Iso.refl _⟩
  | succ a ih =>
    exact ⟨(powerStep L a).mapIso (step_power_swap L M F b).some.symm ≪≫ (ih _).some⟩

theorem grid_combine (L M F : W.Modules) (a b c d : ℕ) :
    Nonempty ((grid L M a b).obj ((grid L M c d).obj F) ≅
      (grid L M (a + c) (b + d)).obj F) := by
  let p := (powerStep L a).mapIso (powers_comm M L ((powerStep M d).obj F) b c).some
  unfold grid
  simp only [Functor.comp_obj, ← power_combine]
  exact ⟨p⟩

end Bivariate
end WP.NefFoundations
