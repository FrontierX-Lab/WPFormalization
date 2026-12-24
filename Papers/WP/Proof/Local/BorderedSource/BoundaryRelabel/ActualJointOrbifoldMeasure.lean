import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualJointOrbifoldChartRestriction
import Papers.WP.Proof.Local.BorderedSource.JointSource
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Measurable reassembly of the original WP slice masses on their true
varying-length quotient, using their genuine finite-action charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs}

/-- A jointly measurable physical FN chart and a common countable open
finite-action atlas make the same original fixed WP measures jointly Borel.
The only fibre weights are the multiplicities proved by orbit overlap. -/
theorem actual_joint_wp_measure_measurable_of_finite_atlas (D : ClassicalBorderedTypeSource S)
    (Z : Set (Fin n))
    (chart : TotalMarkedClass S.referencePeripheral Z ≃ᵐ LengthFace n Z × PositiveFNDomain g n)
    (hChart : ∀ (L : LengthFace n Z) (x : BorderedWP.MarkedClass S.referencePeripheral L.val),
      chart (markedSlice S.referencePeripheral L x) =
        (L, (D.family.coordinates L.val L.nonnegative).chart x))
    (U : ℕ → Set (TotalMarkedClass S.referencePeripheral Z))
    (K : ℕ → Subgroup (MappingClass S.referencePeripheral S.markingGroup))
    (hU : ∀ i, IsOpen (U i)) (hK : ∀ i, Finite (K i))
    (hCover : (⋃ i, totalForgetMarking S.referencePeripheral Z '' U i) = univ)
    (hInv : ∀ (L : LengthFace n Z) i (a : K i),
      BorderedWP.move S.referencePeripheral L.val (D.family.action L.val L.nonnegative) a.val ''
        (markedSlice S.referencePeripheral L ⁻¹' U i) = markedSlice S.referencePeripheral L ⁻¹' U i)
    (hSep : ∀ (L : LengthFace n Z) i (a : MappingClass S.referencePeripheral S.markingGroup),
      a ∉ K i → Disjoint
        (BorderedWP.move S.referencePeripheral L.val (D.family.action L.val L.nonnegative) a ''
          (markedSlice S.referencePeripheral L ⁻¹' U i))
        (markedSlice S.referencePeripheral L ⁻¹' U i)) :
    Measurable (fun L : LengthFace n Z =>
      (D.family.measure L.val L.nonnegative).map (moduliSlice S.referencePeripheral L)) := by
  let P := S.referencePeripheral
  let q := totalForgetMarking P Z
  have hq : Measurable q := (continuous_totalForgetMarking P Z).measurable
  let V (i : ℕ) := q '' U i
  let W := disjointed V
  have hV (i : ℕ) : MeasurableSet (V i) :=
    ((isOpenMap_totalForgetMarking P Z) _ (hU i)).measurableSet
  have hW (i : ℕ) : MeasurableSet (W i) := MeasurableSet.disjointed hV i
  have hWCov : (⋃ i, W i) = univ := iUnion_disjointed.trans hCover
  let N (L : LengthFace n Z) :=
    (D.family.measure L.val L.nonnegative).map (moduliSlice P L)
  let m := positiveCoordinateMeasure g n
  let : SigmaFinite m := SigmaFinite.of_map _ continuous_subtype_val.measurable.aemeasurable (by
    rw [positiveCoordinateMeasure_map]
    infer_instance)
  change Measurable N
  apply Measure.measurable_of_measurable_coe
  intro T hT
  have hUnion : (⋃ i, T ∩ W i) = T := by rw [← inter_iUnion, hWCov, inter_univ]
  have hSum (L : LengthFace n Z) : N L T = ∑' i, N L (T ∩ W i) := by
    calc
      _ = N L (⋃ i, T ∩ W i) := congrArg (N L) hUnion.symm
      _ = _ := measure_iUnion
        ((disjoint_disjointed V).mono fun i j h => h.mono inter_subset_right inter_subset_right)
        (fun i => hT.inter (hW i))
  simp_rw [hSum]
  apply Measurable.tsum
  intro i
  let Tᵢ := T ∩ W i
  have hTᵢ : MeasurableSet Tᵢ := hT.inter (hW i)
  let E := chart.symm ⁻¹' (U i ∩ q ⁻¹' Tᵢ)
  have hE : MeasurableSet E := ((hU i).measurableSet.inter (hTᵢ.preimage hq)).preimage
    chart.symm.measurable
  have hPatch (L : LengthFace n Z) :
      N L Tᵢ = ((Nat.card (K i) : ℝ≥0∞))⁻¹ * m (Prod.mk L ⁻¹' E) := by
    let e := moduliSlice P L
    let q₀ := BorderedWP.forgetMarking P L.val
    let f := D.family.coordinates L.val L.nonnegative
    let ν := D.family.measure L.val L.nonnegative
    let A₀ := e ⁻¹' Tᵢ
    let U₀ := markedSlice P L ⁻¹' U i
    have he : Measurable e := measurable_moduliSlice P L
    have hq₀ : Measurable q₀ := BorderedWP.measurable_forgetMarking P L.val
    have hA₀ : MeasurableSet A₀ := hTᵢ.preimage he
    have hU₀ : MeasurableSet U₀ := ((hU i).preimage (continuous_markedSlice P L)).measurableSet
    have hSub : A₀ ⊆ q₀ '' U₀ := by
      change e ⁻¹' Tᵢ ⊆ BorderedWP.forgetMarking P L.val '' (markedSlice P L ⁻¹' U i)
      rw [← preimage_totalForgetMarking_image_slice P Z L (U i)]
      exact preimage_mono (inter_subset_right.trans (disjointed_subset V i))
    have hLocal := congrArg (fun μ : Measure (BorderedWP.Moduli P L.val) => μ A₀)
      (actual_fixed_wp_chart_restrict_of_joint_atlas D Z U K hU hK hCover L (hInv L) (hSep L) i)
    change (ν.restrict (q₀ '' U₀)) A₀ =
      (((Nat.card (K i) : ℝ≥0∞))⁻¹ • ((BorderedWP.markedFNMeasure f).restrict U₀).map q₀) A₀
      at hLocal
    rw [Measure.restrict_apply hA₀, inter_eq_left.mpr hSub, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hq₀ hA₀, Measure.restrict_apply (hA₀.preimage hq₀)] at hLocal
    change (ν.map e) Tᵢ = _
    rw [Measure.map_apply he hTᵢ, hLocal, BorderedWP.markedFNMeasure,
      Measure.map_apply f.chart.symm.continuous.measurable ((hA₀.preimage hq₀).inter hU₀)]
    have hCoord : f.chart.symm ⁻¹' (q₀ ⁻¹' A₀ ∩ U₀) = Prod.mk L ⁻¹' E := by
      ext z
      have hz : chart.symm (L, z) = markedSlice P L (f.chart.symm z) := by
        apply chart.injective
        rw [chart.apply_symm_apply, hChart, f.chart.apply_symm_apply]
      change (q₀ (f.chart.symm z) ∈ A₀ ∧ f.chart.symm z ∈ U₀) ↔
        (chart.symm (L, z) ∈ U i ∧ q (chart.symm (L, z)) ∈ Tᵢ)
      have hqSlice : q (markedSlice P L (f.chart.symm z)) = e (q₀ (f.chart.symm z)) :=
        totalForgetMarking_markedSlice P Z L (f.chart.symm z)
      rw [hz, hqSlice]
      exact and_comm
    rw [hCoord]
  change Measurable (fun L => N L Tᵢ)
  simp_rw [hPatch]
  exact (measurable_measure_prodMk_left hE).const_mul _

/-- Build the existing joint source from the actual common chart and the
finite geometric atlas, with its true original physical measures. -/
def jointBorderedTypeSourceOfFiniteAtlas (D : ClassicalBorderedTypeSource S)
    (Z : Set (Fin n))
    (chart : TotalMarkedClass S.referencePeripheral Z ≃ᵐ LengthFace n Z × PositiveFNDomain g n)
    (hChart : ∀ (L : LengthFace n Z) (x : BorderedWP.MarkedClass S.referencePeripheral L.val),
      chart (markedSlice S.referencePeripheral L x) =
        (L, (D.family.coordinates L.val L.nonnegative).chart x))
    (U : ℕ → Set (TotalMarkedClass S.referencePeripheral Z))
    (K : ℕ → Subgroup (MappingClass S.referencePeripheral S.markingGroup))
    (hU : ∀ i, IsOpen (U i)) (hK : ∀ i, Finite (K i))
    (hCover : (⋃ i, totalForgetMarking S.referencePeripheral Z '' U i) = univ)
    (hInv : ∀ (L : LengthFace n Z) i (a : K i),
      BorderedWP.move S.referencePeripheral L.val (D.family.action L.val L.nonnegative) a.val ''
        (markedSlice S.referencePeripheral L ⁻¹' U i) = markedSlice S.referencePeripheral L ⁻¹' U i)
    (hSep : ∀ (L : LengthFace n Z) i (a : MappingClass S.referencePeripheral S.markingGroup),
      a ∉ K i → Disjoint
        (BorderedWP.move S.referencePeripheral L.val (D.family.action L.val L.nonnegative) a ''
          (markedSlice S.referencePeripheral L ⁻¹' U i))
        (markedSlice S.referencePeripheral L ⁻¹' U i)) :
    JointBorderedTypeSource D Z where
  chart := chart
  chart_slice := hChart
  measure_measurable := actual_joint_wp_measure_measurable_of_finite_atlas D Z chart hChart
    U K hU hK hCover hInv hSep

end WP.V5.Local.BorderedSource
