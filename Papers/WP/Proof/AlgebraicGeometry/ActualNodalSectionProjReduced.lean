import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalSectionClosedFibreChart
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalSmoothProjReducedAt
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalNodalProjFlatAt
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalExpansionGeometricReduced
import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricallyReducedPointwise
import Papers.WP.Proof.AlgebraicGeometry.ActualProperBasePointwiseCharts

/-! Geometric reducedness of the literal marking-ideal expansion of the original nodal family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Y.IsSeparated]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  (f : X ⟶ Y) [IsProper f] [Flat f] (σ : Y ⟶ X) [IsClosedImmersion σ]
  (hσ : σ ≫ f = 𝟙 Y)

private abbrev c := actualIdealDualRelativeProj_toBase σ.ker
private abbrev q := c σ ≫ f

include hσ in
/-- The original ideal-dual projectivization of a marked proper nodal family
has reduced fibres over every field point of the same original base. -/
theorem actualNodalSectionProj_geometricallyReduced
    (hNodal : ∀ (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ Y), AtWorstNodal (pullback.snd f v)) :
    GeometricallyReduced (q f σ) := by
  let : IsProper (c σ) := actualMarkedIdealDualRelativeProj_toBase_isProper σ
  let : IsProper (q f σ) := inferInstanceAs (IsProper (c σ ≫ f))
  let : GeometricallyReduced f := ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr
    (fun K _ v => atWorstNodal_isReduced _ (hNodal K v))⟩
  apply actualGeometricallyReduced_of_pointwiseFlatCharts (q f σ)
  apply actualPointwiseFlatSourceCharts_of_closedAffineBase (q f σ) (fun {_} j => GeometricallyReduced j)
  intro B v _ x hx
  let z := pullback.fst (q f σ) v x
  by_cases h : c σ z ∈ (σ.ker.support : Set X)
  · obtain ⟨U, hU, m, hm, x', hx', hz, hFib⟩ := actualOriginalSection_closedFibreChart f σ hσ hNodal v x hx h
    let : m.IsMaximal := hm
    rcases hFib with hSmooth | hN
    · exact actualOriginalSmoothProj_reducedChartAtClosedFibre f σ hσ U hU m x' hSmooth hx' z hz
    · obtain ⟨n⟩ := hN
      obtain ⟨d⟩ := actualOriginalNodalProj_etaleChartAtClosedFibre f σ hσ U hU m x' n hx' z hz
      let : Etale d.e := d.eEtale
      let : Etale d.v := d.vEtale
      let : Etale d.j := d.jEtale
      refine ⟨_, d.j, d.point, d.point_eq, inferInstance, ?_⟩
      exact d.projection_eq.symm ▸ expandedEtaleChart_projection_comp_etale_geometricallyReduced _ _ _ _
  · exact actualIdealDualRelativeProj_offSupportReducedChartAt σ.ker f z h

end WP.AlgebraicGeometry.MarkedCurves
