import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCentredFixedFN
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualJointFNOriginRetarget
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroJointBorderedSource
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalFrickeOrbifoldMeasure
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalMarkedBorelLengths

/-! The actual external and internal lengths together with continuous
relative physical center times give joint FN coordinates with the same
original fixed-slice WP measures. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs}

local notation "P" => S.referencePeripheral
local notation "I" => Fin (pantsDimension g n)

private def actual_fixed_FN_twist_origin
    (D : ClassicalBorderedTypeSource S) {Z : Set (Fin n)} (L : LengthFace n Z)
    (q : I → TotalMarkedClass P Z → ℝ)
    (x : PositiveInternalCuffLengths g n) : I → ℝ :=
  fun j => q j (markedSlice P L ((D.family.coordinates L.val L.nonnegative).chart.symm
    (originalZeroTwistCoordinates x)))

private theorem continuous_actual_fixed_FN_twist_origin
    (D : ClassicalBorderedTypeSource S) {Z : Set (Fin n)} (L : LengthFace n Z)
    (q : I → TotalMarkedClass P Z → ℝ) (hq : ∀ i, Continuous (q i)) :
    Continuous (actual_fixed_FN_twist_origin D L q) :=
  continuous_pi fun j => (hq j).comp ((continuous_markedSlice P L).comp
    ((D.family.coordinates L.val L.nonnegative).chart.symm.continuous.comp
      continuous_originalZeroTwistCoordinates))

private def centred_fixed_FN_coordinates
    (D : ClassicalBorderedTypeSource S) {Z : Set (Fin n)} (L : LengthFace n Z)
    (q : I → TotalMarkedClass P Z → ℝ) (hq : ∀ i, Continuous (q i)) :
    BorderedWP.ClassicalFNCoordinates S.pants L.val :=
  (D.family.coordinates L.val L.nonnegative).withContinuousTwistOrigin
    (actual_fixed_FN_twist_origin D L q) (continuous_actual_fixed_FN_twist_origin D L q hq)

/-- The true measured coordinates jointly recentered at the physical
minima have the original external and internal lengths and the original
fixed-slice marked WP measures. -/
theorem exists_actual_centred_joint_FN_chart
    (D : ClassicalBorderedTypeSource S) (Z : Set (Fin n))
    (l : SL2Lift (Deck S.reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (q : I → TotalMarkedClass P Z → ℝ) (hq : ∀ i, Continuous (q i))
    (hCov : ∀ (L : LengthFace n Z) (p : PositiveFNDomain g n) (i j : I) (t : ℝ),
      let c := (D.family.coordinates L.val L.nonnegative).chart
      q j (markedSlice P L (c.symm (borderedFNTwistCoordinate i p t))) =
        q j (markedSlice P L (c.symm p)) - if j = i then t else 0) :
    ∃ (C : ∀ L : LengthFace n Z, BorderedWP.ClassicalFNCoordinates S.pants L.val)
      (e : TotalMarkedClass P Z ≃ᵐ LengthFace n Z × PositiveFNDomain g n),
      (∀ (L : LengthFace n Z) (x : BorderedWP.MarkedClass P L.val),
        e (markedSlice P L x) = (L, (C L).chart x)) ∧
      ∀ L, BorderedWP.markedFNMeasure (C L) =
        BorderedWP.markedFNMeasure (D.family.coordinates L.val L.nonnegative) := by
  classical
  let C (L : LengthFace n Z) := centred_fixed_FN_coordinates D L q hq
  let lengths (x : TotalMarkedClass P Z) : I → ℝ :=
    fun i => actual_totalMarkedPhysicalLength P Z (S.pants.axis i) x
  have hLen (L : LengthFace n Z) (x : BorderedWP.MarkedClass P L.val) :
      lengths (markedSlice P L x) = ((D.family.coordinates L.val L.nonnegative).chart x).val.1 := by
    obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
    funext i
    exact ((D.family.coordinates L.val L.nonnegative).actualLength ρ i).symm
  have hPos (x : TotalMarkedClass P Z) : ∀ i, 0 < lengths x i := by
    obtain ⟨L, y, rfl⟩ := totalMarkedClass_exists_slice P Z x
    rw [hLen]
    exact ((D.family.coordinates L.val L.nonnegative).chart y).property
  let chart (x : TotalMarkedClass P Z) : LengthFace n Z × PositiveFNDomain g n :=
    (totalMarkedLength P Z x, ⟨(lengths x, fun i => -q i x), hPos x⟩)
  have hChart (L : LengthFace n Z) (x : BorderedWP.MarkedClass P L.val) :
      chart (markedSlice P L x) = (L, (C L).chart x) := by
    refine Prod.ext ?_ ?_
    · obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
      rfl
    · apply Subtype.ext
      let c := (D.family.coordinates L.val L.nonnegative).chart
      have hActual := (D.family.coordinates L.val L.nonnegative).withContinuousTwistOrigin_apply
        (actual_fixed_FN_twist_origin D L q) (continuous_actual_fixed_FN_twist_origin D L q hq) x
      change (lengths (markedSlice P L x), fun i => -q i (markedSlice P L x)) = _
      change _ = ((centred_fixed_FN_coordinates D L q hq).chart x).val
      rw [show ((centred_fixed_FN_coordinates D L q hq).chart x).val = _ from hActual]
      refine Prod.ext (hLen L x) ?_
      funext j
      have hA := original_twist_centre_full_coordinate_affine
        (fun p => q j (markedSlice P L (c.symm p))) j (fun p i t => hCov L p i j t) (c x)
      rw [Homeomorph.symm_apply_apply] at hA
      change -q j (markedSlice P L x) =
        (c x).val.2 j - actual_fixed_FN_twist_origin D L q (positiveFNInternalLengths (c x)) j
      rw [hA, neg_sub]
      rfl
  have hChartContinuous : Continuous chart := by
    apply (continuous_actualTotalMarkedLength P Z).prodMk
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_pi fun i =>
        continuous_actual_totalMarkedPhysicalLength P Z l (S.pants.axis i)
    · exact continuous_pi fun i => (hq i).neg
  have hBij : Function.Bijective chart := by
    constructor
    · intro x y h
      obtain ⟨L, p, rfl⟩ := totalMarkedClass_exists_slice P Z x
      obtain ⟨K, r, rfl⟩ := totalMarkedClass_exists_slice P Z y
      rw [hChart, hChart] at h
      have hK : L = K := congrArg Prod.fst h
      subst K
      exact congrArg (markedSlice P L) ((C L).chart.injective (congrArg Prod.snd h))
    · rintro ⟨L, p⟩
      exact ⟨markedSlice P L ((C L).chart.symm p), by rw [hChart, Homeomorph.apply_symm_apply]⟩
  let : StandardBorelSpace (TotalMarkedClass P Z) := actual_totalMarkedFricke_standardBorelSpace P Z
  let e := Equiv.ofBijective chart hBij
  have hE : MeasurableEmbedding chart :=
    hChartContinuous.measurable.measurableEmbedding hBij.injective
  have hInv : Measurable e.symm := by
    intro U hU
    rw [← e.image_eq_preimage_symm]
    exact hE.measurableSet_image.mpr hU
  exact ⟨C, ⟨e, hChartContinuous.measurable, hInv⟩, hChart, fun L =>
    BorderedWP.markedFNMeasure_eq_of_same_physical_cuffs (C L)
      (D.family.coordinates L.val L.nonnegative)⟩

/-- The marked physical waist motions and the fixed physical twist
relations give the exact coordinate covariance of relative center times. -/
theorem actual_fixed_FN_twist_centres_coordinate_covariance
    (D : ClassicalBorderedTypeSource S) (Z : Set (Fin n))
    (F : I → TotalMarkedClass P Z × ℝ → TotalMarkedClass P Z)
    (hRead : ∀ i (L : LengthFace n Z) (ρ σ : BorderedWP.MarkedRepresentation P L.val) (t : ℝ),
      BorderedWP.PhysicalTwistRelation S.pants i ρ σ t →
        F i (markedSlice P L (BorderedWP.toMarkedClass ρ), t) =
          markedSlice P L (BorderedWP.toMarkedClass σ))
    (q : I → TotalMarkedClass P Z → ℝ)
    (hq : ∀ i j x t, q j (F i (x, t)) = q j x - if j = i then t else 0) :
    ∀ (L : LengthFace n Z) (p : PositiveFNDomain g n) (i j : I) (t : ℝ),
      let c := (D.family.coordinates L.val L.nonnegative).chart
      q j (markedSlice P L (c.symm (borderedFNTwistCoordinate i p t))) =
        q j (markedSlice P L (c.symm p)) - if j = i then t else 0 := by
  intro L p i j t
  let C := D.family.coordinates L.val L.nonnegative
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep (C.chart.symm p)
  change BorderedWP.toMarkedClass ρ = C.chart.symm p at hρ
  have hP : C.chart (BorderedWP.toMarkedClass ρ) = p :=
    (congrArg C.chart hρ).trans (C.chart.apply_symm_apply p)
  obtain ⟨σ, hσ, _⟩ := C.physicalTwists ρ i t
  have hT : C.chart (BorderedWP.toMarkedClass σ) = borderedFNTwistCoordinate i p t := by
    apply Subtype.ext
    rw [C.actualTwist ρ σ i t hσ, hP]
    rfl
  change q j (markedSlice P L (C.chart.symm (borderedFNTwistCoordinate i p t))) =
    q j (markedSlice P L (C.chart.symm p)) - if j = i then t else 0
  rw [← hT, Homeomorph.symm_apply_apply, ← hρ, ← hRead i L ρ σ t hσ]
  exact hq i j (markedSlice P L (BorderedWP.toMarkedClass ρ)) t

/-- Compatible centered coordinates on a face produce the joint WP source
while keeping the original normalized zero dictionary and each original
whole-fibre WP measure. -/
theorem exists_actual_joint_source_of_recentered_FN
    (D : ClassicalBorderedTypeSource S) (Z : Set (Fin n))
    (C : ∀ L : LengthFace n Z, BorderedWP.ClassicalFNCoordinates S.pants L.val)
    (e : TotalMarkedClass P Z ≃ᵐ LengthFace n Z × PositiveFNDomain g n)
    (hChart : ∀ (L : LengthFace n Z) (x : BorderedWP.MarkedClass P L.val),
      e (markedSlice P L x) = (L, (C L).chart x)) :
    ∃ D' : ClassicalBorderedTypeSource S,
      (∀ L hL, D'.family.measure L hL = D.family.measure L hL ∧
        D'.toOriginal L hL = D.toOriginal L hL) ∧
      Nonempty (JointBorderedTypeSource D' Z) := by
  classical
  by_cases hZ : Z = univ
  · subst Z
    exact ⟨D, fun _ _ => ⟨rfl, rfl⟩, ⟨actual_zero_jointBorderedTypeSource D⟩⟩
  · let isFace (L : Fin n → ℝ) := ∀ i, (i ∈ Z → L i = 0) ∧ (i ∉ Z → 0 < L i)
    let coordinates (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
        BorderedWP.ClassicalFNCoordinates S.pants L :=
      if h : isFace L then C ⟨L, h⟩ else D.family.coordinates L hL
    have hZero : ¬ isFace (fun _ => 0) := by
      intro h
      apply hZ
      apply eq_univ_of_forall
      intro i
      by_contra hn
      exact (lt_irrefl (0 : ℝ)) ((h i).2 hn)
    let D' := D.retargetSamePhysicalCuffs coordinates (fun x => by
      simp only [coordinates, dite_eq_right hZero])
    refine ⟨D', fun _ _ => ⟨rfl, rfl⟩, ?_⟩
    apply exists_actual_jointBorderedTypeSource_of_measurable_chart_and_proper_action D' Z e ?_
      (actual_total_marking_properlyDiscontinuous P Z S.markingGroup)
    intro L x
    have hL : isFace L.val := L.property
    change e (markedSlice P L x) = (L, (coordinates L.val L.nonnegative).chart x)
    simpa only [coordinates, dite_eq_left hL] using hChart L x

end WP.V5.Local.BorderedSource
