import Papers.WP.Proof.External.Classical.ActualLiftableChartMultipliers

/-! Lift a section on one chart and compute the cleared coefficient on another. -/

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
    (e : (lineDual P).over U ≅ (unit W).over U)
    (hp : HasUnitFrames P)

theorem readSection_power (p : ι → (lineDual P ⟶ unit W)) (i : ι)
    (n k : ℕ) (v : globalSpace q ((powerStep P n).obj G)) :
    readSection q e G (n + k) ((sectionSystem q hp p G).advance i n k v) =
      chartRatio e (p i) ^ k • readSection q e G n v := by
  induction k with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ k ih =>
    let y := (sectionSystem q hp p G).advance i n k v
    change readSection q e G (n + k + 1)
      (nativeMap q ((powerStep P (n + k)).map (mulSection (p i) G)) 0 y) = _
    unfold readSection
    refine (congrArg (chartValue e G (n + k + 1)) (nativeSections_natural q
      ((powerStep P (n + k)).map (mulSection (p i) G)) y)).trans ?_
    refine (chartValue_mul e G (p i) (n + k) _).trans ?_
    rw [pow_succ', mul_smul]
    exact congrArg (chartRatio e (p i) • ·) ih

include hp in
theorem coefficient_power (s : lineDual P ⟶ unit W) (hs : s.over U = e.hom)
    (g : F ⟶ G) (n : ℕ) (v : globalSpace q ((powerStep P n).obj G))
    {V : W.Opens} (p : lineDual P ⟶ unit W)
    (d : (lineDual P).over V ≅ (unit W).over V) (he : p.over V = d.hom)
    (hd : Detects V G) (hl : ChartLifts d g) :
    ∃ k : ℕ, inverseChartRatio e p ^ k ∈ liftCoefficients e g (readSection q e G n v) := by
  let r : Unit → (lineDual P ⟶ unit W) := fun _ => p
  obtain ⟨k, w, hw⟩ := chart_clears q d hp r () he g hd hl n v
  refine ⟨k, (mem_coefficients e s g hs _ _).mpr ⟨n + k, nativeSections q _ w, ?_⟩⟩
  refine (readSection_map q e g (n + k) w).symm.trans ?_
  rw [hw]
  exact readSection_power q e hp r () n k v

end GradedSections
end WP.NefFoundations
