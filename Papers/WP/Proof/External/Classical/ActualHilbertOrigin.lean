import Papers.WP.Proof.External.Classical.ActualHilbertTerminalDegrees

/-! One finite space of sections controls the entire ambient triangle. -/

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


def AmbientVanish (q : W ⟶ Spec (CommRingCat.of K)) (P L M : W.Modules) (n d : ℕ) : Prop :=
  ∀ b c : ℕ, b + c ≤ d → ∀ j : ℕ, j < b + c →
    Subsingleton (actualNativeAffineModuleCohomology q
      ((powerStep P n).obj ((grid L M b c).obj (unit W))) (j + 1))

variable [IsIntegral W] [IsProper q]

theorem finite_at_twist (hp : HasUnitFrames P) (hl : HasSectionCover L) (hm : HasSectionCover M)
    (hf : Module.Finite K (globalSpace q ((powerStep P n).obj (unit W)))) (b c : ℕ) :
    Module.Finite K (globalSpace q
      ((powerStep P n).obj ((grid L M b c).obj (unit W)))) := by
  let _ := proper_noetherian q
  have h : HasSectionCover ((grid L M b c).obj (unit W)) := by
    have hh := hl.pencil hm b c 1
    simp only [pencilInverseLine, Nat.one_mul] at hh
    exact hh
  obtain ⟨s, hs⟩ := h.generated (genericPoint ↥W)
  let _ := inverse_section_mono h.frames s hs.ne_zero
  obtain ⟨O, ho, _, ⟨e⟩⟩ := hp.affine_cover
  let _ := powerStep_mono P O ho e s n
  exact Module.Finite.of_injective _ (global_injective q ((powerStep P n).map s))

theorem AmbientVanish.window (h : AmbientVanish q P L M n d) (hp : HasUnitFrames P)
    (hl : HasSectionCover L) (hm : HasSectionCover M)
    (hf : Module.Finite K (globalSpace q ((powerStep P n).obj (unit W)))) :
    Window q P L M (𝟙 W) n d := by
  intro b c hbc
  have hc : Clear q ((powerStep P n).obj ((grid L M b c).obj (unit W))) (b + c) :=
    ⟨finite_at_twist hp hl hm hf b c, h b c hbc⟩
  exact hc.iso ((powerStep P n).mapIso
    ((grid L M b c).mapIso ((Scheme.Modules.pushforwardId W).app (unit W)).symm))

end Bivariate
end WP.NefFoundations
