import Papers.WP.Proof.External.Classical.ActualGeneratedSectionFiniteness

/-! Dual iteration for a line admitting a generated multiple. -/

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


theorem dual_multiple_step (hm : HasUnitFrames M) (hf : HasUnitFrames F) (k : ℕ) :
    Nonempty ((lineStep (lineDual ((powerStep M k).obj (unit W)))).obj F ≅
      (powerStep (lineDual M) k).obj F) := by
  let N := (powerStep M k).obj (unit W)
  let B := (powerStep (lineDual M) k).obj F
  have hb := hm.dual.iterate hf k
  have hn := hm.iterate (hasUnitFrames_unit W) k
  obtain ⟨O, ho, _, ⟨e⟩⟩ := hn.affine_cover
  let h : (lineStep N).obj B ≅ F :=
    (frame_grid hm hm hb k 0).some ≪≫
      (powers_comm M (lineDual M) F k k).some ≪≫ (dual_cancel hm F k).some
  exact ⟨homIso W (lineDoubleDualIso N O e ho).symm h.symm ≪≫
    lineTwist_cancel_rev N O e ho B⟩

theorem dual_multiple (hm : HasUnitFrames M) (hf : HasUnitFrames F) (k n : ℕ) :
    Nonempty ((powerStep (lineDual ((powerStep M k).obj (unit W))) n).obj F ≅
      (powerStep (lineDual M) (k * n)).obj F) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.mul_zero]
    exact ⟨Iso.refl _⟩
  | succ n ih =>
    have hn := (hm.iterate (hasUnitFrames_unit W) k).dual.tensor hf
    rw [Nat.mul_succ, ← power_combine (lineDual M) F (k * n) k]
    exact ⟨(ih hn).some ≪≫ (powerStep (lineDual M) (k * n)).mapIso
      (dual_multiple_step hm hf k).some⟩

variable [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]

theorem GeneratedPower.finite_origin (g : GeneratedPower q M) (hm : HasUnitFrames M)
    (hd : topologicalKrullDim W ≤ ↑d) {p : ℕ → Prop} (hp : ∀ᶠ n : ℕ in atTop, p n) :
    ∃ n : ℕ, p n ∧ Module.Finite K (globalSpace q ((powerStep (lineDual M) n).obj (unit W))) := by
  obtain ⟨k, hk, hg⟩ := g
  obtain ⟨N, hN⟩ := eventually_atTop.1 hp
  exact ⟨k * N, hN _ (Nat.le_mul_of_pos_left N hk),
    finite_isomorphic (dual_multiple hm (hasUnitFrames_unit W) k N).some
      (finite_twist_ambient hg hd N)⟩

end Bivariate
end WP.NefFoundations
