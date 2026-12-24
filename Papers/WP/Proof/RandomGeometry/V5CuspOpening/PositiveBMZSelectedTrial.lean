import Papers.WP.Proof.RandomGeometry.V5CuspOpening.PositiveBMZChartGeometry
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.SelectedCanonicalFibre

/-! The independently measured BMZ positive chart and native old-to-new
holonomy identification meet in the exact selected cap fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups Classical

universe u v w z

namespace WP.V5.DenseCapCount

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.CuspOpening WP.V5.DenseGeometry WP.V5.GenuineChildCut

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  (Slices : ClassicalBorderedSlices W) (T : MulticurveTopology.{u,v,w,z} G H)

/-- The exact selected positive child chart is dominated by its WP
measure. Moreover, on each original old sample, any genuinely
constructed cutoff on its own positive fold passes the original
selected-fibre test, with its area and energy thresholds left intact. -/
theorem original_cap_bmz_degree_one_trial_transfer {g n N : ℕ} (hN : 2 ≤ N)
    (hs : WP.Stable 0 (N+2)) (F : ClassicalFiniteGeometrySource)
    (D : ClassicalFiniteWPDictionary SB N hs (W.typeData 0 (N+2) hs) F)
    (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=N+1)) (x : PositiveLengths 1)
    (BMZ : ClassicalPositiveBMZChart (Slices.typeSource 0 (N+2) hs) (x.property 0)) :
    let S := T.cut o.val
    let c := originalCapOrbitChild T o
    ∃ realize : FiniteTree × Equiv.Perm (Fin N) → OriginalCapFibre T o x,
      Measurable realize ∧
      labelledChartConstant N • Measure.map realize (labelledCellSum N) ≤
        G.wpMeasure (S.genus c) (S.boundaryCount c) (S.boundaryLengths x.val c) ∧
      ∀ᵐ X ∂wpProbability G 0 (N+2),
        ∀ ht : StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
          let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
          let R := F.realize t
          let Γ := openingFoldSurfaceGroup R.geometry.atlas (openingStrength (x.val 0))
            (openingStrength_pos (x.property 0)).le
          ∀ a E : ℝ≥0∞, HasActualCoreOpeningCutoff Γ a E →
            realize (D.encode X) ∉ physicalBadOpeningFibre Slices S (T.cut_stable o.val) c x a E := by
  intro S c
  obtain ⟨e,hMP,hScreen⟩ := original_cap_fibre_canonical_opening_relabel Slices T hN o x
  let decode := BMZ.decode ∘ openingCodeInsertion N
  have hm : Measurable decode := BMZ.measurable_decode.comp (opening_code_insertion_measurable N)
  have hDom := actual_wp_opening_raw_dominated_of_positive_chart D BMZ.decode
    BMZ.measurable_decode _ BMZ.wp_pushforward
  change Measure.map (decode ∘ D.encode) (G.wpMeasure 0 (N+2) (fun _ => 0)) ≤ _ at hDom
  rw [actual_wp_degree_one_raw_law D decode hm] at hDom
  refine ⟨e ∘ decode,e.measurable.comp hm,?_,?_⟩
  · rw [←Measure.map_map e.measurable hm,←Measure.map_smul _ e.measurable.aemeasurable,←hMP.map_eq]
    exact Measure.map_mono hDom e.measurable
  filter_upwards [actual_bmz_chart_cutoff_ae_iff_opened_fold F D BMZ] with X hEq
  intro ht t R Γ a E hCut hBad
  exact ((hScreen _ a E).mp hBad) ((hEq ht a E).mpr hCut)

end WP.V5.DenseCapCount
