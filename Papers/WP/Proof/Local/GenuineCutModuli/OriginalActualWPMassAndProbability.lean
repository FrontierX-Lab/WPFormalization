import Papers.WP.Proof.Local.GenuineCutModuli.OriginalFixedLengthPantsBound
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMeasuredPantsCover
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOrbifoldProbability

/-! The quantitative original pants cover evaluates finite mass of the
same labelled WP measure and its genuine probability normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.Representation WP.V5.Local.BorderedSource

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)

/-- The original geometric chart cover gives finite total mass for the
same original physical WP measure and the induced literal quotient measure. -/
theorem actual_wp_mass_finite_by_geodesic_pants_cover {g n : ℕ} (st : WP.Stable g n)
    (l : SL2Lift (Deck (W.typeData g n st).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    let S := J.typeSource g n st
    S.family.measure L hL univ ≠ ⊤ ∧ G.wpMeasure g n L univ ≠ ⊤ := by
  intro S
  obtain ⟨bound,hCut⟩ := exists_actual_fixed_length_uniform_pants_cut W J st l L hL
  have hFinite := actual_bordered_mass_finite_of_uniform_pants_bound_on_length_face
    W J st l L hL (S.family.action L hL) (S.family.charts L hL) bound hCut
  have hMass := (S.measure_preserving L hL).measure_preimage (s := univ)
    MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at hMass
  exact ⟨hFinite,hMass.symm.trans_ne hFinite⟩

include J in
/-- Normalizing the same actual finite nonzero WP mass gives the
corresponding probability on the original labelled physical moduli. -/
theorem actual_wp_normalized_probability_by_geodesic_pants_cover
    {g n : ℕ} (st : WP.Stable g n)
    (l : SL2Lift (Deck (W.typeData g n st).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    IsProbabilityMeasure (((G.wpMeasure g n L) univ)⁻¹ • G.wpMeasure g n L) := by
  let S := J.typeSource g n st
  let μ := S.family.measure L hL
  let ν := G.wpMeasure g n L
  let E := S.toOriginal L hL
  have hF := (actual_wp_mass_finite_by_geodesic_pants_cover W J st l L hL).1
  have hProb := BorderedWP.orbifoldMeasureCharts_normalized_probability
    (S.family.charts L hL) hF
  have hMass : μ univ = ν univ := by
    simpa only [preimage_univ] using (S.measure_preserving L hL).measure_preimage (s := univ)
      MeasurableSet.univ.nullMeasurableSet
  have hMap : Measure.map E ((μ univ)⁻¹ • μ) = (ν univ)⁻¹ • ν := by
    rw [Measure.map_smul _ E.measurable.aemeasurable,hMass,(S.measure_preserving L hL).map_eq]
  apply isProbabilityMeasure_iff.mpr
  change ((ν univ)⁻¹ • ν) univ = 1
  rw [← hMap,Measure.map_apply E.measurable MeasurableSet.univ,preimage_univ]
  exact hProb.measure_univ

end WP.V5.GenuineChildCut
