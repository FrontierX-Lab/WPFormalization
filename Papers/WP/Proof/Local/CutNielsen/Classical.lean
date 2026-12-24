import Papers.WP.Proof.Local.CutNielsen.VerifiedCore

/-! One independently sourced ordinary finite-area geodesic-cut/Nielsen-core
and local-area dictionary. No short tuple, selected support, common coset,
WP test, bound or statistical conclusion occurs in its statement. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace WP.V5.Local.CutNielsen.Classical
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.CoreCover

/-- DERIVED ordinary theorem. Complete finite-area ambient quotient, finite
actual essential/distinct simple geodesic cut, and its actual universal-cover
component. The boundary completion has finite area and geodesic boundary,
with cusp ends and no funnel ends. Attaching funnels realizes its COMPLETE
stabilizer quotient, whose convex core is exactly the original completion.
The map of its core area is the ambient area on that original open component;
formal coincident boundary sides remain distinct and have area zero.

Primary scope/derivation: Scott–Wall Lemmas3.12–3.13 (covering stabilizers),
Borthwick–Judge–Perry printed504 (convex core = hull of closed geodesics =
complete surface minus funnels), printed485–487/506 (ends/doubling), Series§8
pp127–129 (Nielsen hull), and ordinary local Riemannian area. See SOURCES.md.
This is not claimed a verbatim numbered theorem about the project's objects. -/
theorem finite_area_cut_core (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)
    (hs : IsSimpleCut Gamma cut) (c : Vertex Gamma cut)
    (hCo : IsCofinite Gamma) (QG : QuotientGeometrySpecification Gamma)
    (QH : QuotientGeometrySpecification (componentSurface Gamma cut c)) :
    coreDomain (componentSurface Gamma cut c).val.group = componentClosure Gamma cut c ∧
      Measure.map (componentCover Gamma cut c)
        ((area (componentSurface Gamma cut c)).restrict (componentCoreRegion Gamma cut c)) =
          (area Gamma).restrict (projection Gamma '' componentRegion Gamma cut c) := by
  have hCore := coreDomain_eq_componentClosure Gamma cut c hs hCo QG
  refine ⟨hCore,?_⟩
  unfold componentCoreRegion
  rw [hCore]
  exact componentCover_closed_area Gamma cut c QG QH

end WP.V5.Local.CutNielsen.Classical
