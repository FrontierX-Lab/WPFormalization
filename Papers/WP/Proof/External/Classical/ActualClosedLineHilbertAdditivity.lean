import Papers.WP.Proof.External.Classical.ActualClosedLineSupport

/-! High twists are used only for lines on closed subschemes, including
nonreduced ones. The restriction argument never uses arbitrary sheaf quotients. -/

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

structure HilbertBounds (q : W ⟶ Spec (CommRingCat.of K)) (P : W.Modules) : Prop where
  frames : HasUnitFrames P
  bounded : ∀ F : W.Modules, ClosedLine F → ∀ᶠ n : ℕ in atTop,
    Module.Finite K (globalSpace q ((powerStep P n).obj F)) ∧
      Subsingleton (actualNativeAffineModuleCohomology q ((powerStep P n).obj F) 1)

namespace Tail

variable (J : Tail) {P : W.Modules}

def weight (q : W ⟶ Spec (CommRingCat.of K)) (P F : W.Modules) : ℝ :=
  J.map (hilbert q P F)

theorem iso (q : W ⟶ Spec (CommRingCat.of K)) (P : W.Modules)
    {F G : W.Modules} (e : F ≅ G) : J.weight q P F = J.weight q P G :=
  congrArg J.map (hilbert_iso q P e)

theorem add (h : HilbertBounds q P) {F G H : W.Modules}
    (hf : ClosedLine F) (hg : ClosedLine G) (s : RestrictionSequence F G H) :
    J.weight q P H = J.weight q P G - J.weight q P F := by
  rw [weight, weight, weight, ← map_sub]
  apply J.congr
  filter_upwards [h.bounded F hf, h.bounded G hg] with n hn hn'
  exact hilbert_difference q h.frames s n hn'.1 hn.2

theorem length (h : HilbertBounds q P) (t : T ⟶ W) [IsClosedImmersion t] [IsFinite (t ≫ q)] :
    J.weight q P (directUnit t) = ((t ≫ q).finrank default : ℝ) :=
  J.constant (Eventually.of_forall (hilbert_point q h.frames t))

end Tail
end Bivariate
end WP.NefFoundations
