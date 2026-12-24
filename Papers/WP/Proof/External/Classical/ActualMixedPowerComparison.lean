import Papers.WP.Proof.External.Classical.ActualTwistPowersFinite

/-! A generated mixed system compares arbitrary powers of the first
inverse line with positive twists of the second one. -/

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


variable [IsProper q] [IsIntegral W] {m s : ℕ}

theorem mixed_step_embedding (hl : HasUnitFrames L) (hm : HasUnitFrames M) (hf : HasUnitFrames F)
    (h : HasGeneratedCharts q (ray L M m s)) :
    ModuleEmbedding ((powerStep L (s * m)).obj F) ((powerStep (lineDual M) s).obj F) := by
  let G := (powerStep L (s * m)).obj F
  let e := (dual_cancel hm G s).some.symm ≪≫
    (powerStep (lineDual M) s).mapIso (powers_comm M L F s (s * m)).some
  exact (ModuleEmbedding.ofIso e).trans
    (power_embedding hm.dual (grid_contract hl hm hf h) s)

theorem mixed_power_embedding (hl : HasUnitFrames L) (hm : HasUnitFrames M) (hf : HasUnitFrames F)
    (h : HasGeneratedCharts q (ray L M m s)) (b : ℕ) :
    ModuleEmbedding ((powerStep L (s * m * b)).obj F)
      ((powerStep (lineDual M) (s * b)).obj F) := by
  induction b with
  | zero =>
    rw [Nat.mul_zero, Nat.mul_zero]
    exact .ofIso (Iso.refl F)
  | succ b ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.add_comm _ (s * m), Nat.add_comm _ s,
      ← power_combine, ← power_combine (lineDual M)]
    exact (mixed_step_embedding hl hm (hl.iterate hf _) h).trans (power_embedding hm.dual ih s)

variable [CharZero K] [IsAlgClosed K] [Uncountable K]

theorem mixed_sections_finite (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (hd : topologicalKrullDim W ≤ ↑d) (g : GeneratedPower q M)
    (h : HasGeneratedCharts q (ray L M m s)) (hs : 0 < s) (h₀ : 0 < m) (b n : ℕ) :
    Module.Finite K (globalSpace q
      ((powerStep (lineDual M) n).obj ((powerStep L b).obj (unit W)))) := by
  have hf := hm.dual.iterate (hl.iterate (hasUnitFrames_unit W) b) n
  let k := s * m
  apply finite_of_positive_power hf (show 0 < k from Nat.mul_pos hs h₀)
  have e := (frame_power_grid hm.dual hl (hasUnitFrames_unit W) n b k).some
  rw [Nat.mul_comm b k] at e
  have hg := hm.dual.iterate (hasUnitFrames_unit W) (n * k)
  let a := e ≪≫ (powers_comm (lineDual M) L (unit W) (n * k) (k * b)).some
  have hu := (ModuleEmbedding.ofIso a).trans (mixed_power_embedding hl hm hg h b)
  exact embedding_sections_finite hu
    (by rw [power_combine]; exact g.finite_all hm hd _)

end Bivariate
end WP.NefFoundations
