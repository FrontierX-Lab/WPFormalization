import Papers.WP.Proof.External.Classical.ActualTwistedHilbertRanks

/-! Restrict all cohomology hypotheses to direct images of invertible
modules along closed immersions, up to isomorphism. -/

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

/-- The module is a line bundle on a closed subscheme. -/
def ClosedLine (F : W.Modules) : Prop :=
  ∃ (T : Scheme.{0}) (t : T ⟶ W) (_ : IsClosedImmersion t) (G : T.Modules),
    HasUnitFrames G ∧ Nonempty (F ≅ (Scheme.Modules.pushforward t).obj G)

variable {F : W.Modules}

theorem ClosedLine.step (hf : ClosedLine F) (hl : HasUnitFrames L) :
    ClosedLine ((lineStep L).obj F) := by
  obtain ⟨T, t, ht, G, hg, ⟨e⟩⟩ := hf
  exact ⟨T, t, ht, _, (hl.pullback t).tensor hg,
    ⟨(lineStep L).mapIso e ≪≫ (stepProjection t G hl).some⟩⟩

theorem ClosedLine.power (hf : ClosedLine F) (hl : HasUnitFrames L) (n : ℕ) :
    ClosedLine ((powerStep L n).obj F) := by
  induction n generalizing F with
  | zero => exact hf
  | succ n ih => exact ih (hf.step hl)

theorem ClosedLine.mixed (hf : ClosedLine F) (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (b c : ℕ) : ClosedLine ((grid L M b c).obj F) :=
  (hf.power hm c).power hl b

theorem direct_unit_closed (t : T ⟶ W) [IsClosedImmersion t] : ClosedLine (directUnit t) :=
  ⟨T, t, inferInstance, _, hasUnitFrames_unit T, ⟨Iso.refl _⟩⟩

theorem direct_ideal_closed {U : Scheme.{0}} (t : T ⟶ W) [IsClosedImmersion t]
    {i : U ⟶ T} {A : T.Modules} (ha : HasUnitFrames A) (e : A ≅ ideal i) :
    ClosedLine ((Scheme.Modules.pushforward t).obj (ideal i)) :=
  ⟨T, t, inferInstance, A, ha, ⟨(Scheme.Modules.pushforward t).mapIso e.symm⟩⟩

end Bivariate
end WP.NefFoundations
