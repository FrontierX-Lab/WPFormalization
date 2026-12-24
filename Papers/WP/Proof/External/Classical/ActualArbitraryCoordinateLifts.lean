import Papers.WP.Proof.External.Classical.ActualSaturatedTwistedSection

/-! The section system may use an arbitrary coordinate family, for instance
the linear combinations used to cut a hyperplane flag. -/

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


variable (q : W ⟶ Spec (CommRingCat.of K))
    (hp : HasUnitFrames P) [IsIntegral T] (t : T ⟶ W) [IsProper (t ≫ q)]
    (g : F ⟶ G)

theorem clears_all_coordinates (hd : IntegralLineSupport t G) (hl : LocalSectionLifts t P g)
    (p : ι → (lineDual P ⟶ unit W)) (i : ι)
    (n : ℕ) (v : globalSpace q ((powerStep P n).obj G)) :
    ∃ (k : ℕ) (w : globalSpace q ((powerStep P (n + k)).obj F)),
      nativeMap q ((powerStep P (n + k)).map g) 0 w =
        (sectionSystem q hp p G).advance i n k v := by
  let x := genericPoint T
  obtain ⟨V, hx, _, d, _, _⟩ := hl x
  rcases coordinate_cases t d (p i) with h | ⟨U, hu, he⟩
  · refine ⟨1, 0, readSection_injective q d (hd.1 V ⟨⟨x, hx⟩⟩) _ ?_⟩
    rw [readSection_power, pow_one, map_zero]
    refine Eq.trans ?_ (hd.2 V _ h (readSection q d G n v)).symm
    unfold readSection
    rw [map_zero, map_zero]
  · let e := asIso ((p i).over U)
    obtain ⟨m, w, hw⟩ := lift_denominator q hp t g hd hl e (p i) rfl n v
    have hy : ∃ y : globalSpace q ((powerStep P (n + m)).obj F),
        readSection q e F (n + m) y = readSection q e F m w := by
      rw [Nat.add_comm]
      exact ⟨_, readSection_advance q e hp p i rfl m n w⟩
    obtain ⟨y, hy⟩ := hy
    refine ⟨m, y, readSection_injective q e (hd.1 U hu) _ ?_⟩
    rw [readSection_map, hy, readSection_advance q e hp p i rfl]
    exact hw

theorem high_onto_of_charts [Finite ι] (hd : IntegralLineSupport t G)
    (hl : LocalSectionLifts t P g) (p : ι → (lineDual P ⟶ unit W))
    (h : (sectionSystem q hp p G).ChainCondition) :
    ∀ᶠ n : ℕ in Filter.atTop, Function.Surjective (nativeMap q ((powerStep P n).map g) 0) :=
  section_high_onto hp p g h (clears_all_coordinates q hp t g hd hl p)

theorem high_difference_of_charts [Finite ι] (hd : IntegralLineSupport t G)
    (hl : LocalSectionLifts t P g) (p : ι → (lineDual P ⟶ unit W))
    (h : (sectionSystem q hp p G).ChainCondition) (f : H ⟶ F)
    (z : f ≫ g = 0) (hs : (ShortComplex.mk f g z).ShortExact)
    (hf : ∀ᶠ n : ℕ in Filter.atTop, Module.Finite K (globalSpace q ((powerStep P n).obj F))) :
    ∀ᶠ n : ℕ in Filter.atTop, hilbert q P G n = hilbert q P F n - hilbert q P H n :=
  section_high_difference hp p f g z hs h hf (clears_all_coordinates q hp t g hd hl p)

end GradedSections
end WP.NefFoundations
