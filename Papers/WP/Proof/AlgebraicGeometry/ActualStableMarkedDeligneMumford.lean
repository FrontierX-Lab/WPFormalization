import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedEtaleAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFiniteDiagonal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexFppfStack

/-! The Deligne–Mumford properties for the actual groupoid of stable marked families. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open StableMarkedFamilyOver
local notation "U" => Spec (CommRingCat.of ℂ)

/-- Fppf descent, a finite unramified diagonal, and an étale presentation
on the same stable marked families, at every stable index. -/
theorem stable_marked_deligne_mumford (g n : ℕ) (hr : 2 < 2 * g + n) :
    (actualStableComplexMarkedFamilyPseudofunctor g n).IsStack (Scheme.fppfTopology.over U) ∧
    (∀ {S : Scheme.{0}} (F G : StableMarkedCurveFamily S g n) (_s : S ⟶ U),
      ∃ Q : Over S, Nonempty ((actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Q) ∧
        IsProper Q.hom ∧ IsFinite Q.hom ∧ FormallyUnramified Q.hom ∧
        LocallyOfFinitePresentation Q.hom) ∧
    (∃ (J : Type) (Y : J → StableMarkedFamilyOver U g n),
      (∀ j, LocallyOfFinitePresentation (Y j).ground) ∧
        ∀ {T : Scheme.{0}} (q : T ⟶ U) (D : StableMarkedCurveFamily T g n), AtlasAt Y q D) :=
  ⟨actualStableComplexMarkedFamily_isStack g n hr, fun F G s =>
    exists_actualStableFiniteDiagonal F G s hr, exists_stable_marked_etale_atlas hr⟩

end WP.AlgebraicGeometry.MarkedCurves
