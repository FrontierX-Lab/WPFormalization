import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginSampledCuspedFN
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginSourceShapeTraces
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginWPDimensionTransfer
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFanNondegeneracy
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Area

/-! Actual original genus-zero WP surfaces have cubic positive origin
faces and one genuine site orbit at every retained null support almost surely. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Topology
open scoped ENNReal MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.External WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.V5.Stage1.NativeQuotient

namespace WP.V5.Brownian.BC

/-- The genuine unmarked labelled locus of cubic positive faces and one
orbit of positive contacts at every retained null support, for each original origin. -/
def ActualOriginGenericLabelledGeometry {Δ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Δ n) : Prop :=
  let _ := C.discrete
  let _ := C.free
  ∀ j : Fin n,
    let P := C.atlas.scaling (C.labels j)
    ActualOriginCubicContacts C.lift.group P ∧ ActualOriginSingleNullOrbit C.lift.group P

universe u v w
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ppsi}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A} {B : SourceBundle A hcomplete}
  {n : ℕ} {hs : WP.Stable 0 n}

set_option maxHeartbeats 2400000 in
-- This comparison follows the actual labelled orbit into the original sampled physical FN chart.
/-- Almost every actual genus-zero WP surface has the original geometric
hypotheses of the cubic and width-one folded origin decoder. -/
theorem actual_wp_ae_origin_cubic_and_single_retained_orbit
    (S : ClassicalWPTypeSource B 0 n hs) (hn : 3 ≤ n) :
    ∀ᵐ X ∂G.wpMeasure 0 n (fun _ => 0), ActualOriginGenericLabelledGeometry (S.sourceCusps X) := by
  classical
  let p (X : G.Moduli 0 n (fun _ => 0)) := ActualOriginGenericLabelledGeometry (S.sourceCusps X)
  obtain ⟨F,r,W,_,hr,hAx,hChart⟩ := actual_marked_cusp_fn_chart_from_axial_word_samples S.fn
  let J := Σ k : Fin (2*(n-3)), ActualOriginShapeFNCode 0 n k.val
  let d (j : J) := j.1.val
  let U (j : J) := actualOriginIntrinsicShapeFNDomain j.2 r
  let f (j : J) := actualOriginIntrinsicShapeFN j.2 r
  refine actual_wp_ae_outside_countable_lower_dimensional_fn_images S F p d U f
      (fun j => actual_origin_intrinsic_shape_fn_differentiableOn j.2 r hr) ?_ ?_
  · intro j
    rw [actual_genus_zero_fn_coordinate_finrank]
    exact j.1.isLt
  · intro x hx
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
    let X := S.q (toMarkedClass ρ)
    let C := S.sourceCusps X
    let _ := C.discrete
    let _ := C.free
    have hBad : ¬ ActualOriginGenericLabelledGeometry C := hx
    have hDeg : ∃ i : Fin n,
        (∃ e : ActualOriginPositiveCenter C i, 3 < actualOriginPositiveFaceValence C i e) ∨
        ∃ j : {j : Fin n // j ≠ i}, 1 < actualOriginRetainedPeriodValence C i j := by
      by_contra! hNone
      apply hBad
      dsimp only [ActualOriginGenericLabelledGeometry]
      intro i
      exact ⟨actual_origin_cubic_contacts_of_quotient_valence C i (hNone i).1,
        actual_origin_single_null_orbit_of_quotient_valence C i (hNone i).2⟩
    obtain ⟨i,hi⟩ := hDeg
    have hArea := (liftForward_measurePreserving (B.group 0 n hs X) C.lift).measure_preimage
      MeasurableSet.univ.nullMeasurableSet
    rw [preimage_univ,B.actualArea] at hArea
    have hf : OrbitSurface.area C.lift.group univ ≠ ⊤ := hArea.trans_ne ENNReal.ofReal_ne_top
    have hA : (OrbitSurface.area C.lift.group univ).toReal = 2 * Real.pi * ((n : ℝ)-2) := by
      rw [hArea,ENNReal.toReal_ofReal]
      · push_cast
        ring
      · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
        push_cast
        exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (by linarith only [hn'])
    let _ : Finite (ActualOriginPositiveCenter C i) :=
      (actual_labelled_three_nearest_quotient_finite C i).to_subtype
    let _ : Fintype (ActualOriginPositiveCenter C i) := Fintype.ofFinite _
    let I := ActualOriginShapeParameterIndex C i
    let _ : Finite I := actual_origin_shape_parameter_index_finite C i
    let _ : Fintype I := Fintype.ofFinite _
    let k := Nat.card I
    let e : I ≃ Fin k := Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
    have hk : k < 2*(n-3) := by
      dsimp only [k,I]
      rw [actual_origin_shape_parameter_index_card]
      have h := (actual_origin_degenerate_fan_parameter_count C i (by omega) hf hA).2 hi
      convert h using 1 <;> omega
    let y := actualOriginShapeCoordinates C i e
    have hS : IsSameLabelledSource S.referencePeripheral ρ (B.group 0 n hs X) C.peripheral :=
      S.sameSource ρ
    have hWord (j : Fin (pantsDimension 0 n)) (l : Fin 4) :=
      actual_origin_labelled_source_axial_word_trace_from_shape ρ C i hS e hf (W j l) (hAx ρ j l)
    choose K hK using hWord
    let t : J := ⟨⟨k,hk⟩,K⟩
    let L j := physicalLength (ρ.val.hom (W j 0))
    let T j l := 2 * Real.cosh (physicalLength (ρ.val.hom (W j l))/2)
    let D j := actualOriginTraceCoefficientSamples (L j) (r j) (T j 1) (T j 2) (T j 3)
    have hD (j) : actualOriginIntrinsicTransverseCoefficients (K j) (r j) y = D j := by
      unfold actualOriginIntrinsicTransverseCoefficients
      have h₀ : actualOriginIntrinsicCuffLength (K j 0) y = L j := (hK j 0).2.1
      have h₁ : actualOriginIntrinsicAbsoluteTrace (K j 1) y = T j 1 := (hK j 1).2.2
      have h₂ : actualOriginIntrinsicAbsoluteTrace (K j 2) y = T j 2 := (hK j 2).2.2
      have h₃ : actualOriginIntrinsicAbsoluteTrace (K j 3) y = T j 3 := (hK j 3).2.2
      rw [h₀,h₁,h₂,h₃]
    have hPos (j) : 0 < L j ∧ 0 < (D j).1 ∧ 0 < (D j).2 := (hChart ρ).1 j
    refine ⟨t,y,?_,?_⟩
    · intro j
      refine ⟨fun l => (hK j l).1,?_,?_,?_⟩
      · exact (hK j 0).2.1.symm ▸ (hPos j).1
      · exact (hD j).symm ▸ (hPos j).2.1
      · exact (hD j).symm ▸ (hPos j).2.2
    · change actualOriginIntrinsicShapeFN K r y = (F.chart (toMarkedClass ρ)).val
      rw [(hChart ρ).2]
      apply Prod.ext
      · exact funext fun j => (hK j 0).2.1
      · funext j
        exact congrArg (fun a : ℝ × ℝ => -(Real.log (a.2/a.1)/(2*r j))) (hD j)

end WP.V5.Brownian.BC
