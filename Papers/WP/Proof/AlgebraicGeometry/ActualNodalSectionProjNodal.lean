import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalSectionClosedFibreChart
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalSmoothProjUnchangedAt
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalNodalProjFlatAt
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualProjUnchangedOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualProperBasePointwiseCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalPointwiseEtale
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalProjectionEtaleBase

/-! Original field-fibre nodality of the literal marking-ideal expansion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Y.IsSeparated]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  (f : X ⟶ Y) [IsProper f] [Flat f] (σ : Y ⟶ X) [IsClosedImmersion σ]
  (hσ : σ ≫ f = 𝟙 Y)

private abbrev E := actualIdealDualRelativeProj σ.ker
private abbrev c := actualIdealDualRelativeProj_toBase σ.ker
private abbrev q := c σ ≫ f

include hσ in
/-- Each actual field fibre of the original marking-ideal expansion is
nodal, with local charts on its original curve and affine node. -/
theorem actualNodalSectionProj_atWorstNodal
    (hNodal : ∀ (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ Y), AtWorstNodal (pullback.snd f v))
    (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ Y) :
    AtWorstNodal (pullback.snd (q f σ) v) := by
  let : IsProper (c σ) := actualMarkedIdealDualRelativeProj_toBase_isProper σ
  let : IsProper (q f σ) := inferInstanceAs (IsProper (c σ ≫ f))
  let P {Q : Scheme.{0}} (j : Q ⟶ E σ) : Prop :=
    Etale j ∧ ∀ (L : Type) [Field L] (t : Spec (CommRingCat.of L) ⟶ Y),
      AtWorstNodal (pullback.snd (j ≫ q f σ) t)
  have hUnchanged (x : E σ) (h : ∃ (Q : Scheme.{0}) (j : Q ⟶ E σ) (y : Q),
      j y = x ∧ IsOpenImmersion j ∧ IsOpenImmersion (j ≫ c σ)) :
      ∃ (Q : Scheme.{0}) (j : Q ⟶ E σ) (y : Q), j y = x ∧ Flat j ∧ P j := by
    obtain ⟨Q, j, y, hj, hOpen, hOld⟩ := h
    let : IsOpenImmersion j := hOpen
    let : IsOpenImmersion (j ≫ c σ) := hOld
    refine ⟨Q, j, y, hj, inferInstance, inferInstance, ?_⟩
    intro L _ t
    rw [show j ≫ q f σ = (j ≫ c σ) ≫ f from (Category.assoc _ _ _).symm]
    exact actualNodalFieldFibres_precompEtale f (j ≫ c σ) hNodal t
  have hCharts := actualPointwiseFlatSourceChartMaps_of_closedAffineBase (q f σ) P (by
    intro B a _ x hx
    let z := pullback.fst (q f σ) a x
    by_cases h : c σ z ∈ (σ.ker.support : Set X)
    · obtain ⟨U, hU, m, hMax, x', hx', hz, hFib⟩ :=
        actualOriginalSection_closedFibreChart f σ hσ hNodal a x hx h
      let : m.IsMaximal := hMax
      rcases hFib with hSmooth | hNode
      · obtain ⟨V, hV, hIso⟩ :=
          actualOriginalSmoothProj_unchangedAffineAtClosedFibre f σ hσ U hU m x' hSmooth hx' z hz
        exact hUnchanged z (actualIdealDualRelativeProj_unchangedOpenChartAt σ.ker V z hV hIso)
      · obtain ⟨n⟩ := hNode
        obtain ⟨d⟩ := actualOriginalNodalProj_etaleChartAtClosedFibre f σ hσ U hU m x' n hx' z hz
        let : Etale d.e := d.eEtale
        let : Etale d.v := d.vEtale
        let : Etale d.j := d.jEtale
        refine ⟨_, d.j, d.point, d.point_eq, inferInstance, d.jEtale, ?_⟩
        intro L _ t
        rw [d.projection_eq]
        apply actualNodalProjection_compEtaleBase _ d.v _ t
        intro M _ r
        rw [← Spec.map_preimage r]
        exact expandedEtaleChart_fieldFibre_atWorstNodal d.u d.w d.e (Spec.preimage r).hom
    · exact hUnchanged z (actualIdealDualRelativeProj_offSupportOpenChartAt σ.ker z h))
  apply actualNodalFieldFibres_of_pointwiseEtaleCharts (q f σ) _ K v
  intro x
  obtain ⟨Q, j, z, hz, _, hEt, h⟩ := hCharts x
  exact ⟨Q, j, z, hz, hEt, h⟩

end WP.AlgebraicGeometry.MarkedCurves
