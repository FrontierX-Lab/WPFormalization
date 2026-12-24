import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualJointOrbifoldMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTotalBorderedMarkingAction
import Mathlib.Topology.Algebra.ConstMulAction
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalOrbifoldTopology

/-! Proper discontinuity of the actual total marking action supplies the
common countable finite-action atlas for the original WP measures. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Topology

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs}

/-- A jointly measurable physical coordinate chart and compact-transporter
finiteness of the original total action suffice for the full joint WP
measure field with its existing fixed-slice measure. -/
theorem exists_actual_jointBorderedTypeSource_of_measurable_chart_and_proper_action
    (D : ClassicalBorderedTypeSource S)
    (Z : Set (Fin n))
    (chart : TotalMarkedClass S.referencePeripheral Z ≃ᵐ LengthFace n Z × PositiveFNDomain g n)
    (hChart : ∀ (L : LengthFace n Z) (x : BorderedWP.MarkedClass S.referencePeripheral L.val),
      chart (markedSlice S.referencePeripheral L x) =
        (L, (D.family.coordinates L.val L.nonnegative).chart x))
    (hProper : letI := actualTotalMarkedAction S.referencePeripheral Z S.markingGroup
      ProperlyDiscontinuousSMul (MappingClass S.referencePeripheral S.markingGroup)
        (TotalMarkedClass S.referencePeripheral Z)) :
    Nonempty (JointBorderedTypeSource D Z) := by
  classical
  let P := S.referencePeripheral
  let Y := TotalMarkedClass P Z
  let M := S.markingGroup
  let K := MappingClass P M
  let : MulAction K Y := actualTotalMarkedAction P Z M
  let : ContinuousConstSMul K Y := ⟨continuous_actualTotalMarkedMove P Z M⟩
  let : ProperlyDiscontinuousSMul K Y := hProper
  let : SecondCountableTopology Y := actual_totalMarkedFricke_secondCountableTopology P Z
  choose U hU hx hInv hSep using
    (fun x : Y => actual_total_marked_finite_isotropy_neighborhood P Z M hProper x)
  obtain ⟨T, hCount, hCov⟩ := TopologicalSpace.countable_cover_nhds
    (fun x => (hU x).mem_nhds (hx x))
  have hCoverPoint (x : Y) : ∃ y ∈ T, x ∈ U y := by
    have h : x ∈ ⋃ (y : Y) (_ : y ∈ T), U y := hCov.symm ▸ mem_univ x
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp h
    exact ⟨y, hy, hxy⟩
  let L₀ : LengthFace n Z := ⟨fun i => if i ∈ Z then 0 else 1, by
    intro i
    exact ⟨fun hi => by simp [hi], fun hi => by simp [hi]⟩⟩
  let x₀ := chart.symm (L₀, ⟨(fun _ => 1, 0), fun _ => zero_lt_one⟩)
  obtain ⟨y₀, hy₀, _⟩ := hCoverPoint x₀
  let : Nonempty T := ⟨⟨y₀, hy₀⟩⟩
  let : Countable T := hCount.to_subtype
  obtain ⟨j, hj⟩ := exists_surjective_nat T
  let c (i : ℕ) : Y := (j i).val
  let V (i : ℕ) := U (c i)
  let Q (i : ℕ) := MulAction.stabilizer K (c i)
  have hFinite (i : ℕ) : Finite (Q i) :=
    (ProperlyDiscontinuousSMul.finite_stabilizer (c i)).to_subtype
  have hImageCover : (⋃ i, totalForgetMarking P Z '' V i) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨x, rfl⟩ := (surjective_totalForgetMarking P Z) z
    obtain ⟨y, hy, hxy⟩ := hCoverPoint x
    obtain ⟨i, hi⟩ := hj ⟨y, hy⟩
    have hc : c i = y := congrArg Subtype.val hi
    have hxi : x ∈ V i := by
      change x ∈ U (c i)
      rwa [hc]
    exact mem_iUnion.mpr ⟨i, x, hxi, rfl⟩
  refine ⟨jointBorderedTypeSourceOfFiniteAtlas D Z chart hChart V Q
    (fun i => hU (c i)) hFinite hImageCover ?_ ?_⟩
  · intro L i a
    let C := D.family.action L.val L.nonnegative
    let : MulAction K (BorderedWP.MarkedClass P L.val) := C.action
    let V₀ := markedSlice P L ⁻¹' V i
    have hIn (b : Q i) (x : BorderedWP.MarkedClass P L.val) (hx : x ∈ V₀) :
        BorderedWP.move P L.val C b.val x ∈ V₀ := by
      change markedSlice P L (BorderedWP.move P L.val C b.val x) ∈ V i
      rw [← actualTotalMarkedMove_markedSlice P Z M L C b.val x]
      have hImage : actualTotalMarkedMove P Z M b.val (markedSlice P L x) ∈
          (b.val • ·) '' U (c i) := ⟨markedSlice P L x, hx, rfl⟩
      rw [hInv (c i) b] at hImage
      exact hImage
    refine subset_antisymm (fun _ ⟨x, hx, he⟩ => he ▸ hIn a x hx) ?_
    intro x hx
    exact ⟨BorderedWP.move P L.val C a⁻¹.val x, hIn a⁻¹ x hx, smul_inv_smul a.val x⟩
  · intro L i a ha
    let C := D.family.action L.val L.nonnegative
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hy
    have ha' : a • c i ≠ c i := ha
    apply disjoint_left.mp (hSep (c i) a ha') _ hy
    exact ⟨markedSlice P L x, hx, actualTotalMarkedMove_markedSlice P Z M L C a x⟩

/-- The actual joint physical homeomorphism and compact-transporter
finiteness of the original total action suffice for the full joint WP
measure field with its existing fixed-slice measure. -/
theorem exists_actual_jointBorderedTypeSource_of_proper_action (D : ClassicalBorderedTypeSource S)
    (Z : Set (Fin n))
    (chart : TotalMarkedClass S.referencePeripheral Z ≃ₜ LengthFace n Z × PositiveFNDomain g n)
    (hChart : ∀ (L : LengthFace n Z) (x : BorderedWP.MarkedClass S.referencePeripheral L.val),
      chart (markedSlice S.referencePeripheral L x) =
        (L, (D.family.coordinates L.val L.nonnegative).chart x))
    (hProper : letI := actualTotalMarkedAction S.referencePeripheral Z S.markingGroup
      ProperlyDiscontinuousSMul (MappingClass S.referencePeripheral S.markingGroup)
        (TotalMarkedClass S.referencePeripheral Z)) :
    Nonempty (JointBorderedTypeSource D Z) :=
  exists_actual_jointBorderedTypeSource_of_measurable_chart_and_proper_action D Z
    chart.toMeasurableEquiv hChart hProper

end WP.V5.Local.BorderedSource
