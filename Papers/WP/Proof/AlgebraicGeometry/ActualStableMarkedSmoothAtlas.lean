import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedUnobstructed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedDeligneMumford

/-! Smooth presentation of the actual stable marked stack at every stable index. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open StableMarkedFamilyOver
local notation "U" => Spec (CommRingCat.of ℂ)

theorem smooth_of_chartAtlas {g n : ℕ} (hr : 2 < 2 * g + n)
    {ι : Type} {Y : ι → StableMarkedFamilyOver U g n}
    [∀ i, LocallyOfFinitePresentation (Y i).ground] (h : chartAtlas Y) (i : ι) :
    Smooth (Y i).ground :=
  PencilSlice.smooth_atlas (Y := Y) (SocleLift.unobstructed g n)
    ((atlas_iff_complex_and_smallExtensions hr).mpr
      ((chartAtlas_iff_smallExtensions hr).mp h)) i

/-- Fppf descent, a finite unramified diagonal, and a smooth étale atlas
on the same stable marked families, at every stable index. -/
theorem smooth_stable_marked_deligne_mumford (g n : ℕ) (hr : 2 < 2 * g + n) :
    (actualStableComplexMarkedFamilyPseudofunctor g n).IsStack (Scheme.fppfTopology.over U) ∧
    (∀ {S : Scheme.{0}} (F G : StableMarkedCurveFamily S g n) (_s : S ⟶ U),
      ∃ Q : Over S, Nonempty ((actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Q) ∧
        IsProper Q.hom ∧ IsFinite Q.hom ∧ FormallyUnramified Q.hom ∧
        LocallyOfFinitePresentation Q.hom) ∧
    (∃ (J : Type) (Y : J → StableMarkedFamilyOver U g n),
      (∀ j, Smooth (Y j).ground) ∧
        ∀ {T : Scheme.{0}} (q : T ⟶ U) (D : StableMarkedCurveFamily T g n), AtlasAt Y q D) := by
  obtain ⟨hs, hd, J, Y, hl, ha⟩ := stable_marked_deligne_mumford g n hr
  let _ : ∀ j, LocallyOfFinitePresentation (Y j).ground := hl
  exact ⟨hs, hd, J, Y, PencilSlice.smooth_atlas (Y := Y) (SocleLift.unobstructed g n) ha, ha⟩

end WP.AlgebraicGeometry.MarkedCurves
