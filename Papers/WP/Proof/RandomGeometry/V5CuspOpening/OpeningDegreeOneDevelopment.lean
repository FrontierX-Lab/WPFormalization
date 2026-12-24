import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningActualPositiveCells
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningBMZDevelopedHolonomy

/-! Literal positive BMZ development on the degree-one branch. The
opening is supported on the original strict labelled cells and the
raw pushforward has their original angular weights and permutations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry WP.V5.DenseGeometry
open WP.External WP.External.HyperbolicPacking

namespace WP.V5.CuspOpening

open WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.FiniteForestGeometry
open WP.V5.Brownian.BC.OpeningHead WP.V5.Brownian.BC.SideDevelopment

theorem labelled_opening_strict_cells_ae (N : ℕ) :
    ∀ᵐ x ∂labelledCellSum N, ∃ i y, actualFiniteWPLabelledShapeCode (N := N) i y = x := by
  let F (q : Σ i : ActualFiniteWPLabelledShape N, ActualFiniteWPStrictShapeCell i) :=
    actualFiniteWPLabelledShapeCode q.1 q.2
  have hR : MeasurableSet (range F) := (strict_opening_code_embedding N).measurableSet_range
  have h : ∀ᵐ x ∂labelledCellSum N, x ∈ range F := by
    rw [← actual_finite_wp_labelled_shape_measure_sum N,ae_iff]
    change Measure.sum (fun i : ActualFiniteWPLabelledShape N =>
      (actualFiniteWPStrictShapeCellMeasure i).map (actualFiniteWPLabelledShapeCode i))
        (range F)ᶜ = 0
    rw [Measure.sum_apply _ hR.compl]
    apply ENNReal.tsum_eq_zero.mpr
    intro i
    rw [Measure.map_apply (measurable_actual_finite_wp_labelled_shape_code i) hR.compl]
    have hE : actualFiniteWPLabelledShapeCode i ⁻¹' (range F)ᶜ = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun y hy => hy ⟨⟨i,y⟩,rfl⟩)
    rw [hE,measure_empty]
  filter_upwards [h] with x hx
  obtain ⟨⟨i,y⟩,he⟩ := hx
  exact ⟨i,y,he⟩

theorem original_opening_bmz_developed_holonomy (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) {L : ℝ} (hL : 0 < L) :
    let D := R.geometry.atlas
    (∀ (v w : Vertex (.inl t.val)) (j k : Fin 3), AdjacentSides (.inl t.val) v j w k →
      D.chart w = D.chart v * developingStep j k
        (bmzOpeningHalfShear (.inl t.val) v j + bmzOpeningHalfShear (.inl t.val) w k)) ∧
    Subgroup.closure (range (bmzDegreeOneDevelopedLeafPairing D.chart hL)) =
      (openingFoldSurfaceGroup D (openingStrength L) (openingStrength_pos hL).le).val.group := by
  intro D
  have hA (v w : Vertex (.inl t.val)) (j k : Fin 3) (h : AdjacentSides (.inl t.val) v j w k) :
      D.chart w = D.chart v * developingStep j k
        (bmzOpeningHalfShear (.inl t.val) v j + bmzOpeningHalfShear (.inl t.val) w k) := by
    rw [← vertex_centre_eq_bmz_opening_half_shear (.inl t.val) t.property v j,
      ← vertex_centre_eq_bmz_opening_half_shear (.inl t.val) t.property w k]
    exact chart_step D _ _ _ _ h
  refine ⟨hA,?_⟩
  rw [bmz_degree_one_glued_holonomy_eq_actual_opening t R D.chart hA hL,D.root_chart]
  have hId : (MulAut.conj (1 : PSL2)).toMonoidHom = MonoidHom.id _ := by
    apply MonoidHom.ext
    intro x
    simp
  rw [hId,Subgroup.map_id]

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry Ψ}
  {H : HyperbolicCurveGeometry G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {N : ℕ} {hs : WP.Stable 0 (N + 2)} {W : ClassicalWPTypeSource B 0 (N + 2) hs}
  (J : ClassicalBorderedTypeSource W) {L : ℝ} (hL : 0 < L)

/-- Measurable opening of the actual labelled sample by exact positive
BMZ development. Only one-leaf codes occur in the pushforward. -/
theorem exists_actual_bmz_degree_one_development (hN : 1 ≤ N) :
    let D := actualFiniteWPDictionary W
    ∃ decode : FiniteTree × Equiv.Perm (Fin N) →
        G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) L),
      Measurable decode ∧ Measurable (decode ∘ D.encode) ∧
      (∀ i y, PositiveDegreeOneOpeningGeometry J hL i y
        (decode (actualFiniteWPLabelledShapeCode i y))) ∧
      Measure.map (decode ∘ D.encode) (G.wpMeasure 0 (N + 2) (fun _ => 0)) =
        labelledChartConstant N • Measure.sum (fun i : ActualFiniteWPLabelledShape N =>
          (actualFiniteWPStrictShapeCellMeasure i).map
            (decode ∘ actualFiniteWPLabelledShapeCode i)) ∧
      ∀ᵐ x ∂labelledCellSum N,
        ∃ t : StrictFiniteTree 0, t.val = x.1 ∧ ∃ A : Vertex (.inl t.val) → PSL2,
        (∀ (v w : Vertex (.inl t.val)) (j k : Fin 3), AdjacentSides (.inl t.val) v j w k →
          A w = A v * developingStep j k
            (bmzOpeningHalfShear (.inl t.val) v j + bmzOpeningHalfShear (.inl t.val) w k)) ∧
        ∃ η : BorderedWP.MarkedRepresentation W.referencePeripheral
          (oneBoundaryLengths (N + 2) L),
          J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hL.le) (BorderedWP.toModuli η) =
            decode x ∧ (BorderedWP.markedImage η).val.group =
              Subgroup.closure (range (bmzDegreeOneDevelopedLeafPairing A hL)) := by
  intro D
  obtain ⟨f,hf,hF,hG⟩ := exists_actual_measurable_degree_one_opening J hL hN
  refine ⟨f,hf,hF,hG,?_,?_⟩
  · rw [actual_wp_degree_one_raw_law D f hf,← actual_finite_wp_labelled_shape_measure_sum N,
      Measure.map_sum hf.aemeasurable]
    apply congrArg (fun μ => labelledChartConstant N • Measure.sum μ)
    exact funext fun i => Measure.map_map hf (measurable_actual_finite_wp_labelled_shape_code i)
  · filter_upwards [labelled_opening_strict_cells_ae N] with x hx
    obtain ⟨i,y,rfl⟩ := hx
    let t : StrictFiniteTree 0 := ⟨⟨i.1.val,y.val⟩,y.property⟩
    let S := actualFiniteWPNormalizedGeometrySource.realize t
    obtain ⟨η,hη,hRange,_⟩ := hG i y
    obtain ⟨hA,hHol⟩ := original_opening_bmz_developed_holonomy t S hL
    exact ⟨t,rfl,S.geometry.atlas.chart,hA,η,hη,hRange.trans hHol.symm⟩

end WP.V5.CuspOpening
