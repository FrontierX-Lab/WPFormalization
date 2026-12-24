import Papers.WP.Proof.AlgebraicGeometry.ActualClutchChartDrop
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedImmersionRange

/-! Recover a Cartesian map between residual models inside a comparison of joined models. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable TopologicalSpace SepTree.Cutting
open StableMarkedFamilyOver
local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S S' X Y Z X' Y' Z' : Scheme.{0}}
    {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}
    {c : X ⟶ Y} {l : Y ⟶ Z}
    {p' : X' ⟶ S'} {q' : Y' ⟶ S'} {r' : Z' ⟶ S'}
    {d : X' ⟶ Y'} {l' : Y' ⟶ Z'}
    {u : X ⟶ X'} {w : Z ⟶ Z'} {f : S ⟶ S'}

private theorem range_eq [Surjective c] [Surjective d] {u : X ⟶ X'} {l' : Y' ⟶ Z}
    (he : c ≫ l = u ≫ d ≫ l') [Surjective u] : Set.range l = Set.range l' := by
  have h (a : X) : l (c a) = l' (d (u a)) := congrArg (fun F => F a) he
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := c.surjective y
    exact ⟨_,(h x).symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := d.surjective y
    obtain ⟨a,rfl⟩ := u.surjective x
    exact ⟨_,h a⟩

set_option maxHeartbeats 850000 in
-- The two candidate residual subschemes have the same range by surjectivity of contraction.
theorem restrict_cartesian [IsReduced Y] [IsReduced (pullback q' f)]
    [IsClosedImmersion l] [IsClosedImmersion l'] [Surjective c] [Surjective d]
    (hc : c ≫ q = p) (hd : d ≫ q' = p') (hl : l ≫ r = q) (hl' : l' ≫ r' = q')
    (hu : IsPullback u p p' f) (hw : IsPullback w r r' f)
    (he : c ≫ l ≫ w = u ≫ d ≫ l') :
    ∃ v : Y ⟶ Y', IsPullback v q q' f ∧ c ≫ v = u ≫ d := by
  let _ : IsClosedImmersion (fibreMap f l' hl') :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (fibreMap_pullback f l' hl').flip inferInstance
  let _ : Surjective (fibreMap f d hd) :=
    MorphismProperty.of_isPullback (P := @Surjective)
      (fibreMap_pullback f d hd).flip inferInstance
  have eq : c ≫ l ≫ hw.isoPullback.hom =
      hu.isoPullback.hom ≫ fibreMap f d hd ≫ fibreMap f l' hl' := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hw.isoPullback_hom_fst, fibreMap_fst,
        fibreMap_fst_assoc, hu.isoPullback_hom_fst_assoc,he]
    · simp only [Category.assoc, hw.isoPullback_hom_snd, fibreMap_snd,
        hu.isoPullback_hom_snd,hl,hc]
  obtain ⟨e,he'⟩ := reducedClosedImmersion_exists_iso_of_range_eq _ _ (range_eq eq)
  have hv : e.hom ≫ pullback.snd q' f = q := by
    rw [← fibreMap_snd f l' hl',← Category.assoc,he',Category.assoc,
      hw.isoPullback_hom_snd,hl]
  refine ⟨e.hom ≫ pullback.fst q' f, IsPullback.of_iso_pullback ⟨?_⟩ e rfl hv,?_⟩
  · rw [Category.assoc,pullback.condition,← Category.assoc,hv]
  apply (cancel_mono l').mp
  rw [Category.assoc,Category.assoc, ← fibreMap_fst f l' hl',← Category.assoc e.hom,
    he', Category.assoc, hw.isoPullback_hom_fst,he, Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
