import Papers.WP.Proof.External.Classical.ActualFramedProductTensor

/-! Reindex the actual mixed grids by the two original primitive inverse lines. -/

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


theorem frame_power_grid (hl : HasUnitFrames L) (hm : HasUnitFrames M) (hf : HasUnitFrames F)
    (b c a : ℕ) :
    Nonempty ((powerStep ((grid L M b c).obj (unit W)) a).obj F ≅
      (grid L M (b * a) (c * a)).obj F) := by
  induction a generalizing F with
  | zero =>
    rw [Nat.mul_zero, Nat.mul_zero]
    exact ⟨Iso.refl _⟩
  | succ a ih =>
    have hd : HasUnitFrames ((grid L M b c).obj (unit W)) :=
      hl.iterate (hm.iterate (hasUnitFrames_unit W) c) b
    rw [Nat.mul_succ, Nat.mul_succ]
    exact ⟨(ih (hd.tensor hf)).some ≪≫
      (grid L M (b * a) (c * a)).mapIso (frame_grid hl hm hf b c).some ≪≫
      (grid_combine L M F _ _ _ _).some⟩

abbrev ray (L M : W.Modules) (m s : ℕ) := pencilInverseLine L M m 1 s

theorem ray_grid (hl : HasUnitFrames L) (hm : HasUnitFrames M) (m s b c : ℕ) :
    Nonempty ((grid (ray L M m s) (ray L M 0 s) b c).obj (unit W) ≅
      (grid L M (s * b * m) (s * b + s * c)).obj (unit W)) := by
  let B := (powerStep (ray L M 0 s) c).obj (unit W)
  have hb : HasUnitFrames B := (hl.pencil hm 0 1 s).iterate (hasUnitFrames_unit W) c
  have e := (frame_power_grid hl hm (hasUnitFrames_unit W) (s * 0) (s * 1) c).some
  have g := (frame_power_grid hl hm hb (s * m) (s * 1) b).some
  have h₁ : s * b * m = s * m * b + s * 0 * c := by ring
  have h₂ : s * b + s * c = s * 1 * b + s * 1 * c := by ring
  rw [h₁, h₂]
  exact ⟨g ≪≫ (grid L M _ _).mapIso e ≪≫ (grid_combine L M (unit W) _ _ _ _).some⟩

theorem ray_ranks (q : W ⟶ Spec (CommRingCat.of K)) (P : W.Modules)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M) (m s n b c : ℕ) :
    ranks q P (ray L M m s) (ray L M 0 s) n b c =
      ranks q P L M n (s * b * m) (s * b + s * c) :=
  congrFun (hilbert_iso q P (ray_grid hl hm m s b c).some) n

end Bivariate
end WP.NefFoundations
