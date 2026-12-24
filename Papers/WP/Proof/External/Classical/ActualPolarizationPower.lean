import Papers.WP.Proof.External.Classical.ActualScaledCutsFromMixedSections

/-! Replace a polarization by any fixed positive power, using the
original tensor functors and the same line bundles on the same scheme. -/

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

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


variable {M : W.Modules}

theorem dual_power_step (hm : HasUnitFrames M) (hf : HasUnitFrames F) (s : ℕ) :
    Nonempty ((lineStep (lineDual ((powerStep M s).obj (unit W)))).obj F ≅
      (powerStep (lineDual M) s).obj F) := by
  let D := (powerStep M s).obj (unit W)
  let G := (powerStep (lineDual M) s).obj F
  have hd := hm.iterate (hasUnitFrames_unit W) s
  let a : F ≅ (lineStep D).obj G := (dual_cancel hm F s).some.symm ≪≫
    (powers_comm (lineDual M) M F s s).some ≪≫
    (frame_grid hm hm (hm.dual.iterate hf s) s 0).some.symm
  exact ⟨(lineStep (lineDual D)).mapIso a ≪≫ (dual_cancel hd G 1).some⟩

theorem dual_power_product (hm : HasUnitFrames M) (hf : HasUnitFrames F) (s n : ℕ) :
    Nonempty ((powerStep (lineDual ((powerStep M s).obj (unit W))) n).obj F ≅
      (powerStep (lineDual M) (n * s)).obj F) := by
  induction n generalizing F with
  | zero => rw [Nat.zero_mul]; exact ⟨Iso.refl _⟩
  | succ n ih =>
    let D := lineDual ((powerStep M s).obj (unit W))
    rw [Nat.succ_mul, ← power_combine (lineDual M) F (n * s) s]
    exact ⟨(powerStep D n).mapIso (dual_power_step hm hf s).some ≪≫
      (ih (hm.dual.iterate hf s)).some⟩

open Filter

theorem eventually_multiple {p : ℕ → Prop} (h : ∀ᶠ n : ℕ in atTop, p n)
    {s : ℕ} (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, p (n * s) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact eventually_atTop.mpr ⟨N, fun n hn => hN _ (hn.trans (Nat.le_mul_of_pos_right n hs))⟩

end GradedSections
end WP.NefFoundations
