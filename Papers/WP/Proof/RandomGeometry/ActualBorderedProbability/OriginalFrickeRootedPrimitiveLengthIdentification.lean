import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualZeroFrickeRootedPrimitiveLengthLaw
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.OriginalRootedPrimitiveLengthLaw

/-! The intrinsic all-cusp Fricke and original ambient WP constructions
give the same joint law, including the dependence of the root on its surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.SurfaceRooting

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs}

/-- Equality of the full joint laws on the same primitive point measure and
same area-rooted group, through the original zero-boundary moduli identification. -/
theorem originalRootedPrimitiveLengthLaw_eq_actual_zeroFricke (D : ClassicalBorderedTypeSource S) :
    originalRootedPrimitiveLengthLaw D =
      actualZeroFrickeRootedPrimitiveLengthLaw S.referencePeripheral
        (D.family.measure (fun _ => 0) (fun _ => le_rfl)) := by
  let P := S.referencePeripheral
  let L : Fin n → ℝ := fun _ => 0
  have hL : ∀ i, 0 ≤ L i := fun _ => le_rfl
  let e := D.toOriginal L hL
  let ν := D.family.measure L hL
  let μ := (ν univ)⁻¹ • ν
  let η := wpProbability G g n
  let f := actualPrimitiveLengthMeasure P L
  let φ (p : G.Moduli g n L × SurfaceGroup) := (f (e.symm p.1), p.2)
  let ψ (p : Moduli P L × SurfaceGroup) := (f p.1, p.2)
  have hφ : Measurable φ :=
    ((measurable_originalWPPrimitiveLengthProcess D L hL).comp measurable_fst).prodMk
      measurable_snd
  have hψ : Measurable ψ :=
    ((measurable_actualPrimitiveLengthMeasure P L).comp measurable_fst).prodMk measurable_snd
  have hmp := D.measure_preserving L hL
  have hm : ν univ = G.wpMeasure g n L univ := by
    simpa only [preimage_univ] using hmp.measure_preimage (s := univ)
      MeasurableSet.univ.nullMeasurableSet
  have hMap : μ.map e = η := by
    change Measure.map e ((ν univ)⁻¹ • ν) = (G.wpMeasure g n L univ)⁻¹ • G.wpMeasure g n L
    rw [Measure.map_smul _ e.measurable.aemeasurable, hm, hmp.map_eq]
  let : IsProbabilityMeasure μ := orbifoldMeasureCharts_normalized_probability
    (D.family.charts L hL) (hm.trans_ne (G.finite_volume g n L hs hL))
  let : IsProbabilityMeasure η := hMap ▸
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  apply Measure.ext
  intro U hU
  unfold originalRootedPrimitiveLengthLaw actualZeroFrickeRootedPrimitiveLengthLaw
  change (Measure.map φ _) U = (Measure.map ψ _) U
  rw [Measure.map_apply hφ hU, Measure.map_apply hψ hU,
    Measure.compProd_apply (hφ hU), Measure.compProd_apply (hψ hU)]
  change (∫⁻ X, surfaceFrameLaw (B.cofiniteGroup g n hs X) (Prod.mk X ⁻¹' (φ ⁻¹' U)) ∂η) =
    ∫⁻ x, zeroFrickeRootLaw P (actualZeroSliceIdentification P) x (Prod.mk x ⁻¹' (ψ ⁻¹' U)) ∂μ
  rw [← hMap, lintegral_map_equiv]
  apply lintegral_congr
  intro x
  have hZero : zeroFrickeRootLaw P (actualZeroSliceIdentification P) x =
      zeroFrickeRootLaw P D.family.zero x := by
    obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
    rfl
  have he : e.symm (e x) = x := e.symm_apply_apply x
  have hRead := zeroFrickeRootLaw_eq_source D (e x)
  change zeroFrickeRootLaw P D.family.zero (e.symm (e x)) = _ at hRead
  rw [he] at hRead
  rw [hZero, hRead]
  congr 1
  ext Γ
  simp only [mem_preimage, φ, ψ]
  rw [he]

end WP.V5.Local.BorderedSource
