import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalNodalProjFlatAt
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalSmoothProjFlatAt
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalSectionClosedFibreChart
import Papers.WP.Proof.AlgebraicGeometry.ActualProperFlatClosedBaseCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualFlatSourceChartBaseRestriction

/-! Flatness of the literal marking-ideal expansion of the original nodal family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Y.IsSeparated]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  (f : X ⟶ Y) [IsProper f] [Flat f] (σ : Y ⟶ X) [IsClosedImmersion σ]
  (hσ : σ ≫ f = 𝟙 Y)

private abbrev E := actualIdealDualRelativeProj σ.ker
private abbrev c := actualIdealDualRelativeProj_toBase σ.ker
private abbrev q := c σ ≫ f

include hσ in
/-- The original ideal-dual expansion is genuinely flat over the same base of
marked points. All source charts here belong to the actual projectivization. -/
theorem actualNodalSectionProj_flat
    (hNodal : ∀ (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ Y), AtWorstNodal (pullback.snd f v)) :
    Flat (q f σ) := by
  let : IsProper (c σ) := actualMarkedIdealDualRelativeProj_toBase_isProper σ
  let : IsProper (q f σ) := inferInstanceAs (IsProper (c σ ≫ f))
  apply actualProperFlat_ofFlatChartsAtClosedBaseRestrictions
  intro B v _ x hx
  let z := pullback.fst (q f σ) v x
  have hChart : ∃ (Q : Scheme.{0}) (j : Q ⟶ E σ) (s : Q),
      j s = z ∧ Flat j ∧ Flat (j ≫ c σ ≫ f) := by
    by_cases h : c σ z ∈ (σ.ker.support : Set X)
    · obtain ⟨U, hU, m, hm, x', hx', hz, hFib⟩ := actualOriginalSection_closedFibreChart f σ hσ hNodal v x hx h
      let : m.IsMaximal := hm
      rcases hFib with hSmooth | hN
      · exact actualOriginalSmoothProj_flatChartAtClosedFibre f σ hσ U hU m x' hSmooth hx' z hz
      · obtain ⟨n⟩ := hN
        exact actualOriginalNodalProj_flatChartAtClosedFibre f σ hσ U hU m x' n hx' z hz
    · exact actualIdealDualRelativeProj_offSupportFlatChartAt σ.ker f z h
  obtain ⟨Q, j, t₀, hj, hFlat, hjf⟩ := hChart
  let : Flat j := hFlat
  exact actualFlatSourceChart_openBaseRestriction (q f σ) v j hjf x t₀ hj

end WP.AlgebraicGeometry.MarkedCurves
