import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCentredFixedFN
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualJointFNOriginRetarget
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOriginalReferenceTwistCentres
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
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g} {Z : Set (Fin n)}

local notation "I" => Fin (pantsDimension g n)

variable (initial : ∀ L : LengthFace n Z, BorderedWP.ClassicalFNCoordinates D L.val)

private def physical_fixed_FN_twist_origin
    (L : LengthFace n Z)
    (q : I → TotalMarkedClass P Z → ℝ)
    (x : PositiveInternalCuffLengths g n) : I → ℝ :=
  fun j => q j (markedSlice P L ((initial L).chart.symm
    (originalZeroTwistCoordinates x)))

private theorem continuous_physical_fixed_FN_twist_origin
    (L : LengthFace n Z)
    (q : I → TotalMarkedClass P Z → ℝ) (hq : ∀ i, Continuous (q i)) :
    Continuous (physical_fixed_FN_twist_origin initial L q) :=
  continuous_pi fun j => (hq j).comp ((continuous_markedSlice P L).comp
    ((initial L).chart.symm.continuous.comp
      continuous_originalZeroTwistCoordinates))

private def centred_fixed_FN_coordinates
    (L : LengthFace n Z)
    (q : I → TotalMarkedClass P Z → ℝ) (hq : ∀ i, Continuous (q i)) :
    BorderedWP.ClassicalFNCoordinates D L.val :=
  (initial L).withContinuousTwistOrigin
    (physical_fixed_FN_twist_origin initial L q)
    (continuous_physical_fixed_FN_twist_origin initial L q hq)

/-- The true measured coordinates jointly recentered at the physical
minima have the original external and internal lengths and the original
fixed-slice marked WP measures. -/
private theorem exists_actual_reference_centred_chart_of_covariance
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (q : I → TotalMarkedClass P Z → ℝ) (hq : ∀ i, Continuous (q i))
    (hCov : ∀ (L : LengthFace n Z) (p : PositiveFNDomain g n) (i j : I) (t : ℝ),
      let c := (initial L).chart
      q j (markedSlice P L (c.symm (borderedFNTwistCoordinate i p t))) =
        q j (markedSlice P L (c.symm p)) - if j = i then t else 0) :
    ∃ (C : ∀ L : LengthFace n Z, BorderedWP.ClassicalFNCoordinates D L.val)
      (e : TotalMarkedClass P Z ≃ᵐ LengthFace n Z × PositiveFNDomain g n),
      (∀ (L : LengthFace n Z) (x : BorderedWP.MarkedClass P L.val),
        e (markedSlice P L x) = (L, (C L).chart x)) ∧
      ∀ L, BorderedWP.markedFNMeasure (C L) =
        BorderedWP.markedFNMeasure (initial L) := by
  classical
  let C (L : LengthFace n Z) := centred_fixed_FN_coordinates initial L q hq
  let lengths (x : TotalMarkedClass P Z) : I → ℝ :=
    fun i => actual_totalMarkedPhysicalLength P Z (D.axis i) x
  have hLen (L : LengthFace n Z) (x : BorderedWP.MarkedClass P L.val) :
      lengths (markedSlice P L x) = ((initial L).chart x).val.1 := by
    obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
    funext i
    exact ((initial L).actualLength ρ i).symm
  have hPos (x : TotalMarkedClass P Z) : ∀ i, 0 < lengths x i := by
    obtain ⟨L, y, rfl⟩ := totalMarkedClass_exists_slice P Z x
    rw [hLen]
    exact ((initial L).chart y).property
  let chart (x : TotalMarkedClass P Z) : LengthFace n Z × PositiveFNDomain g n :=
    (totalMarkedLength P Z x, ⟨(lengths x, fun i => -q i x), hPos x⟩)
  have hChart (L : LengthFace n Z) (x : BorderedWP.MarkedClass P L.val) :
      chart (markedSlice P L x) = (L, (C L).chart x) := by
    refine Prod.ext ?_ ?_
    · obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
      rfl
    · apply Subtype.ext
      let c := (initial L).chart
      have hActual := (initial L).withContinuousTwistOrigin_apply
        (physical_fixed_FN_twist_origin initial L q)
        (continuous_physical_fixed_FN_twist_origin initial L q hq) x
      change (lengths (markedSlice P L x), fun i => -q i (markedSlice P L x)) = _
      change _ = ((centred_fixed_FN_coordinates initial L q hq).chart x).val
      rw [show ((centred_fixed_FN_coordinates initial L q hq).chart x).val = _ from hActual]
      refine Prod.ext (hLen L x) ?_
      funext j
      have hA := original_twist_centre_full_coordinate_affine
        (fun p => q j (markedSlice P L (c.symm p))) j (fun p i t => hCov L p i j t) (c x)
      rw [Homeomorph.symm_apply_apply] at hA
      change -q j (markedSlice P L x) =
        (c x).val.2 j -
          physical_fixed_FN_twist_origin initial L q (positiveFNInternalLengths (c x)) j
      rw [hA, neg_sub]
      rfl
  have hChartContinuous : Continuous chart := by
    apply (continuous_actualTotalMarkedLength P Z).prodMk
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_pi fun i =>
        continuous_actual_totalMarkedPhysicalLength P Z l (D.axis i)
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
      (initial L)⟩

/-- The marked physical waist motions and the fixed physical twist
relations give the exact coordinate covariance of relative center times. -/
private theorem reference_fixed_FN_centre_covariance
    (F : I → TotalMarkedClass P Z × ℝ → TotalMarkedClass P Z)
    (hRead : ∀ i (L : LengthFace n Z) (ρ σ : BorderedWP.MarkedRepresentation P L.val) (t : ℝ),
      BorderedWP.PhysicalTwistRelation D i ρ σ t →
        F i (markedSlice P L (BorderedWP.toMarkedClass ρ), t) =
          markedSlice P L (BorderedWP.toMarkedClass σ))
    (q : I → TotalMarkedClass P Z → ℝ)
    (hq : ∀ i j x t, q j (F i (x, t)) = q j x - if j = i then t else 0) :
    ∀ (L : LengthFace n Z) (p : PositiveFNDomain g n) (i j : I) (t : ℝ),
      let c := (initial L).chart
      q j (markedSlice P L (c.symm (borderedFNTwistCoordinate i p t))) =
        q j (markedSlice P L (c.symm p)) - if j = i then t else 0 := by
  intro L p i j t
  let C := initial L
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

/-- The jointly measurable original FN chart is obtained from the actual
physical centers and any family of fixed physical charts. The selected
coordinates induce precisely the same fixed-slice marked WP measures. -/
theorem exists_actual_reference_centred_joint_FN_coordinates
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    ∃ (C : ∀ L : LengthFace n Z, BorderedWP.ClassicalFNCoordinates D L.val)
      (e : TotalMarkedClass P Z ≃ᵐ LengthFace n Z × PositiveFNDomain g n),
      (∀ (L : LengthFace n Z) (x : BorderedWP.MarkedClass P L.val),
        e (markedSlice P L x) = (L, (C L).chart x)) ∧
      ∀ L, BorderedWP.markedFNMeasure (C L) = BorderedWP.markedFNMeasure (initial L) := by
  obtain ⟨F,q,_,hRead,hq,hCov⟩ := exists_actual_original_reference_twist_centre_times l D Z
  exact exists_actual_reference_centred_chart_of_covariance initial l q hq
    (reference_fixed_FN_centre_covariance initial F hRead q (fun i j => hCov j i))

end WP.V5.Local.BorderedSource
