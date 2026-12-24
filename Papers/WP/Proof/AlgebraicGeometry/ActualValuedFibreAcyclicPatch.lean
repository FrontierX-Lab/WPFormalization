import Papers.WP.Proof.AlgebraicGeometry.ActualValuedFibreComparison

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.AffineH1 WP.Geometry.RelativeP1 ConicContraction
open Opposite

namespace Clean

variable {K : Type} [Field K] (φ : R →+* K) [Algebra ℂ R]
    {p : S ⟶ Spec (CommRingCat.of R)} [IsSeparated p] {s : Spec (CommRingCat.of R) ⟶ S}
    (F : AxisChart p s) (d : R) (D : Patch F.inc F.away.ι (F.projection d))
    {t : T ⟶ S} {u : T ⟶ Spec (CommRingCat.of K)}
    {v : U ⟶ D.src} {g : U ⟶ T}

set_option maxHeartbeats 1200000 in
-- Pull the affine and unchanged charts through the same Cartesian fibre.
/-- Every scalar fibre of the patch map has a cover by acyclic affine charts. -/
theorem patch (h : IsPullback t u p (Spec.map (CommRingCat.ofHom φ)))
    (k : IsPullback v g D.down t) : Covered g := by
  let a := pullback.fst t F.inc
  let b := pullback.fst t F.away.ι
  have hc (x : T) : x ∈ Set.range a ∨ x ∈ Set.range b := by
    change x ∈ (pullback.fst t F.inc).opensRange ∨ x ∈ (pullback.fst t F.away.ι).opensRange
    rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.opensRange_pullbackFst]
    exact F.cover (t x)
  apply covered hc
  · have hs := (IsPullback.of_hasPullback t F.inc).flip.paste_vert h
    have he : F.mapped d ≫ toBase ℂ R (AxisChart.parameter d) = F.inc ≫ p := by
      rw [AxisChart.mapped, Category.assoc, RelativeP1.polynomialChart_ground]
      exact F.base
    rw [← he] at hs
    have ha := IsPullback.of_hasPullback g (pullback.fst t F.inc)
    have hk := ha.paste_horiz k
    rw [pullback.condition] at hk
    have hq := (hk.of_right' D.inner.flip).paste_horiz
      (IsPullback.of_hasPullback (F.mapped d) (AxisChart.contract d)).flip
    intro X _ l _
    refine comparison (AxisChart.parameter d) φ hs ?_ hq ha l
    rintro _ ⟨y,rfl⟩
    exact ⟨F.coord y, rfl⟩
  · have hb := IsPullback.of_hasPullback g (pullback.fst t F.away.ι)
    have hl := hb.paste_horiz k
    rw [pullback.condition] at hl
    have h' := hl.of_right' D.outer.flip
    have : IsIso (pullback.snd g b) := by
      change IsIso (pullback.snd g (pullback.fst t F.away.ι))
      rw [← h'.isoPullback_hom_snd]
      infer_instance
    intro X _ l _
    exact actualContractionAcyclicChart_of_iso this l

end Clean

end WP.AlgebraicGeometry.MarkedCurves.SepTree
