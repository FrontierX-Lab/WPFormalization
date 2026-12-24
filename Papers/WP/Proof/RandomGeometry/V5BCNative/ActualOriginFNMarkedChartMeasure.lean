import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNLogLambdaChartMeasure
import Papers.WP.Proof.Local.WeilPetersson.FNCoordinates

/-! Flatten the genuine length and twist product measure of the original
marked surface before applying the actual log-lambda chart Jacobian. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements

namespace WP.V5.Brownian.BC

local notation "Slot(" g ", " n ")" => Fin (pantsDimension g n)
local notation "Coord(" g ", " n ")" => ((Slot(g, n) ⊕ Slot(g, n)) → ℝ)

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g}

/-- Actual FN length entries occupy the left slots and the twists the
right slots, with the original physical twist unit unchanged. -/
def actualOriginMarkedFNFlat (F : ClassicalFNCoordinates D) : MarkedClass P → Coord(g, n) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Slot(g, n) ⊕ Slot(g, n) => ℝ)).symm ∘
    Subtype.val ∘ F.chart

theorem measurableEmbedding_actual_origin_marked_fn_flat (F : ClassicalFNCoordinates D) :
    MeasurableEmbedding (actualOriginMarkedFNFlat F) :=
  let L := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Slot(g, n) ⊕ Slot(g, n) => ℝ)).symm
  L.measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe (fnPositiveCone_open g n).measurableSet).comp
      F.chart.toMeasurableEquiv.measurableEmbedding)

/-- The original marked measure is exactly ordinary volume on the
actual flattened positive-length region. -/
theorem actual_origin_marked_fn_flat_measure (F : ClassicalFNCoordinates D) :
    (markedFNMeasure F).map (actualOriginMarkedFNFlat F) =
      (volume : Measure (Coord(g, n))).restrict {x | ∀ j, 0 < x (.inl j)} := by
  let L := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Slot(g, n) ⊕ Slot(g, n) => ℝ)).symm
  let V : Set (Coord(g, n)) := {x | ∀ j, 0 < x (.inl j)}
  have hV : MeasurableSet V := by
    rw [show V = ⋂ j : Slot(g, n), {x : Coord(g, n) | 0 < x (.inl j)} by
      ext x
      simp only [V,mem_ofPred_eq,mem_iInter]]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt measurable_const (measurable_pi_apply (Sum.inl j))
  have hCone : L ⁻¹' V = fnPositiveCone g n := rfl
  have hG := (measurableEmbedding_actual_origin_marked_fn_flat F).measurable
  rw [markedFNMeasure,Measure.map_map hG F.chart.symm.continuous.measurable]
  have hComp : actualOriginMarkedFNFlat F ∘ F.chart.symm = L ∘ Subtype.val := by
    funext x
    simp [actualOriginMarkedFNFlat,Function.comp_def,L]
  rw [hComp,←Measure.map_map L.measurable measurable_subtype_coe,positiveCoordinateMeasure_map,
    ←hCone,←Measure.restrict_map L.measurable hV]
  exact congrArg (fun ν : Measure (Coord(g, n)) => ν.restrict V)
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Slot(g, n) ⊕ Slot(g, n) => ℝ)).map_eq

/-- A measurable chart piece in these physical coordinates carries the
same restricted volume as its exact preimage on the original marked space. -/
theorem actual_origin_marked_fn_restrict_chart_measure (F : ClassicalFNCoordinates D)
    (U : Set (Coord(g, n))) (hU : MeasurableSet U) (hPositive : ∀ x ∈ U, ∀ j, 0 < x (.inl j)) :
    ((markedFNMeasure F).restrict (actualOriginMarkedFNFlat F ⁻¹' U)).map
      (actualOriginMarkedFNFlat F) = (volume : Measure (Coord(g, n))).restrict U := by
  have hSub : U ⊆ {x : Coord(g, n) | ∀ j, 0 < x (.inl j)} := hPositive
  rw [←Measure.restrict_map (measurableEmbedding_actual_origin_marked_fn_flat F).measurable hU,
    actual_origin_marked_fn_flat_measure F,Measure.restrict_restrict hU,
    inter_eq_left.mpr hSub]

/-- The actual cubic log-ratio change of variables of an original
marked chart gives its restricted marked WP density. -/
theorem actual_origin_marked_fn_log_ratio_chart_pushforward (F : ClassicalFNCoordinates D)
    {κ : Type*} [Fintype κ] (e : (Slot(g, n) ⊕ Slot(g, n)) ≃ Fin 2 × κ)
    (U : Set (Coord(g, n))) (hU : MeasurableSet U) (hPositive : ∀ x ∈ U, ∀ j, 0 < x (.inl j))
    (f : Coord(g, n) → Coord(g, n)) (hf : Measurable f) (hinj : InjOn f U)
    (A : Coord(g, n) → (Coord(g, n) →L[ℝ] Coord(g, n)))
    (hA : ∀ x ∈ U, HasFDerivWithinAt f (A x) U x)
    (v : Coord(g, n) → (Slot(g, n) ⊕ Slot(g, n)) → κ → Fin 3 → ℝ)
    (hColumn : ∀ x ∈ U, ∀ a b : Slot(g, n) ⊕ Slot(g, n),
      A x (Pi.single b 1) a = actualOriginLogRatioVariationMatrix (v x) (e a) b)
    (s : Coord(g, n) → Slot(g, n) → ℝ) (hs : ∀ x ∈ U, ∀ i, (s x i) ^ 2 = 1)
    (hLength : ∀ x ∈ U, ∀ i j : Slot(g, n), ∑ t,
      actualOriginCyclicLogLambdaPair (v x (.inr i) t) (v x (.inl j) t) =
        -(Matrix.diagonal (s x)) i j)
    (hTwist : ∀ x ∈ U, ∀ i j : Slot(g, n), ∑ t,
      actualOriginCyclicLogLambdaPair (v x (.inr i) t) (v x (.inr j) t) = 0) :
    ((markedFNMeasure F).restrict (actualOriginMarkedFNFlat F ⁻¹' U)).map
        (f ∘ actualOriginMarkedFNFlat F) =
      (2 : ℝ≥0∞) ^ Fintype.card κ • volume.restrict (f '' U) := by
  rw [←Measure.map_map hf (measurableEmbedding_actual_origin_marked_fn_flat F).measurable,
    actual_origin_marked_fn_restrict_chart_measure F U hU hPositive]
  exact actual_origin_fn_log_ratios_chart_pushforward e U hU f hinj A hA v hColumn s hs
    hLength hTwist

end WP.V5.Brownian.BC
