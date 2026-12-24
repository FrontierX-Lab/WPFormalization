import Papers.WP.Proof.External.Classical.ActualMixedRelativeRestriction

/-! The relative dimension difference on an arbitrary mixed grid
reduces to ambient surjectivity onto the next closed subscheme. -/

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


variable {R : Scheme.{0}} {L M : W.Modules} {n : ℕ} (t : T ⟶ W) (i : R ⟶ T)

def GridOnto (q : W ⟶ Spec (CommRingCat.of K)) (P L M : W.Modules) (t : T ⟶ W) : Prop :=
  ∀ b c : ℕ, ∀ᶠ n : ℕ in Filter.atTop, Function.Surjective
    (nativeMap q ((powerStep P n).map ((grid L M b c).map
      (WP.Geometry.SectionConormal.evaluation t))) 0)

theorem grid_exact (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (b c : ℕ) (S : ShortComplex W.Modules) (hs : S.ShortExact) :
    ((S.map (powerStep M c)).map (powerStep L b)).ShortExact := by
  obtain ⟨O, ho, _, ⟨u⟩⟩ := hl.affine_cover
  obtain ⟨A, ha, _, ⟨v⟩⟩ := hm.affine_cover
  exact powerStep_shortExact L O ho u b (S.map (powerStep M c))
    (powerStep_shortExact M A ha v c S hs)

variable [IsClosedImmersion t] [IsClosedImmersion i]

theorem grid_onto_cut (hp : HasUnitFrames P) (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (ho : GridOnto q P L M (i ≫ t)) (b c : ℕ)
    (hf : ∀ n, FiniteSection q P n ((grid L M b c).obj (directUnit t))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      flagRanks q P L M (i ≫ t) n b c = flagRanks q P L M t n b c -
        hilbert q P ((grid L M b c).obj ((Scheme.Modules.pushforward t).obj (ideal i))) n := by
  let S := ShortComplex.mk (inclusion i) (WP.Geometry.SectionConormal.evaluation i)
    (inclusion_evaluation i)
  let A := S.map (Scheme.Modules.pushforward t)
  have hs := grid_exact hl hm b c A (image_shortExact t S (closed_divisor_short i))
  let B := (A.map (powerStep M c)).map (powerStep L b)
  let e := (grid L M b c).mapIso ((Scheme.Modules.pushforwardComp i t).app (unit R))
  filter_upwards [ho b c] with n hn
  have hu : Function.Surjective (nativeMap q ((powerStep P n).map B.g) 0) :=
    relative_onto t i q (grid L M b c ⋙ powerStep P n) hn
  exact (congrFun (hilbert_iso q P e.symm) n).trans
    (rank_difference_of_onto hp B.f B.g B.zero hs n (hf n) hu)

end GradedSections
end WP.NefFoundations
