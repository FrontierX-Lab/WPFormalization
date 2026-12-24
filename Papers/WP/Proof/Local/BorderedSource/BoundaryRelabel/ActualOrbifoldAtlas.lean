import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOrbifoldChartMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualBorderedMarkingAction
import Mathlib.Topology.Algebra.ConstMulAction

/-! Proper discontinuity of the original marking action supplies the
finite-isotropy charts on the actual physical quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.BorderedWP

open Set Function _root_.Topology MeasureTheory
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g} {L : Fin n → ℝ} {M : GeometricMarkingGroup P}
  (B : InversePrecompositionAction P L M)

private theorem forgetMarking_surjective : Surjective (forgetMarking P L) := by
  intro y
  obtain ⟨r,rfl⟩ := Quot.exists_rep y
  exact ⟨toMarkedClass r,rfl⟩

include B in
/-- Forgetting the actual marking is an open map on the original
fixed-boundary quotients. -/
theorem isOpenMap_forgetMarking : IsOpenMap (forgetMarking P L) := by
  let q : MarkedRepresentation P L → Moduli P L := toModuli
  let hq : IsQuotientMap q := isQuotientMap_quot_mk
  intro U hU
  apply hq.isCoinducing.isOpen_preimage.mp
  let p : MarkedRepresentation P L → MarkedClass P L := toMarkedClass
  have hSat : q ⁻¹' (forgetMarking P L '' U) =
      p ⁻¹' ⋃ a : MappingClass P M, move P L B a '' U := by
    ext ρ
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨a,ha⟩ := (B.orbit_fibres x (p ρ)).mp h
      exact mem_iUnion.mpr ⟨a,x,hx,ha⟩
    · intro h
      obtain ⟨a,x,hx,ha⟩ := mem_iUnion.mp h
      exact ⟨x,hx,(B.orbit_fibres x (p ρ)).mpr ⟨a,ha⟩⟩
  rw [hSat]
  let : MulAction (MappingClass P M) (MarkedClass P L) := B.action
  let : ContinuousConstSMul (MappingClass P M) (MarkedClass P L) := ⟨B.continuous⟩
  exact (isOpen_iUnion fun a : MappingClass P M => isOpenMap_smul a U hU).preimage
    (continuous_quot_mk : Continuous p)

private theorem exists_stabilizer_neighbourhood
    {K X : Type*} [Group K] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MulAction K X] [ContinuousConstSMul K X] [ProperlyDiscontinuousSMul K X] (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      (∀ a : MulAction.stabilizer K x, (a.val • ·) '' U = U) ∧
      ∀ a : K, a • x ≠ x → Disjoint ((a • ·) '' U) U := by
  obtain ⟨V,hV,hSep⟩ := ProperlyDiscontinuousSMul.exists_nhds_disjoint_image K x
  let H := MulAction.stabilizer K x
  let : Finite H := (ProperlyDiscontinuousSMul.finite_stabilizer x).to_subtype
  let U := ⋂ c : H, (c.val • ·) '' interior V
  have hOpen : IsOpen U := isOpen_iInter_of_finite fun c : H =>
    isOpenMap_smul c.val _ isOpen_interior
  have hx : x ∈ U := mem_iInter.mpr (fun c : H =>
    ⟨x, mem_interior_iff_mem_nhds.mpr hV, c.property⟩)
  have hSub : U ⊆ V := by
    intro y hy
    obtain ⟨z,hz,hzy⟩ := mem_iInter.mp hy (1 : H)
    change ((1 : H) : K) • z = y at hzy
    simp only [Subgroup.coe_one, one_smul] at hzy
    exact hzy ▸ interior_subset hz
  have hInvSub (a : H) : (a.val • ·) '' U ⊆ U := by
    rintro _ ⟨y,hy,rfl⟩
    refine mem_iInter.mpr fun c => ?_
    obtain ⟨w,hw,hwy⟩ := mem_iInter.mp hy (a⁻¹*c)
    refine ⟨w,hw,?_⟩
    change (↑c : K) • w = (↑a : K) • y
    change (↑(a⁻¹*c) : K) • w = y at hwy
    rw [← hwy, ← mul_smul, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
  refine ⟨U,hOpen,hx,fun a => subset_antisymm (hInvSub a) ?_,fun a h => ?_⟩
  · intro y hy
    refine ⟨a.val⁻¹ • y,hInvSub a⁻¹ ⟨y,hy,rfl⟩,smul_inv_smul _ _⟩
  · exact (hSep a h).mono (image_mono hSub) hSub

/-- Proper discontinuity and invariance of the original marked FN measure
produce the full original orbifold atlas and its quotient measure. -/
theorem exists_orbifoldMeasureCharts_of_properlyDiscontinuous
    (F : ClassicalFNCoordinates D L)
    (hProper : letI := B.action
      ProperlyDiscontinuousSMul (MappingClass P M) (MarkedClass P L))
    (hPres : ∀ a : MappingClass P M,
      MeasurePreserving (move P L B a) (markedFNMeasure F) (markedFNMeasure F)) :
    ∃ ν : Measure (Moduli P L), Nonempty (OrbifoldMeasureCharts P F M B ν) := by
  let : MulAction (MappingClass P M) (MarkedClass P L) := B.action
  let : ContinuousConstSMul (MappingClass P M) (MarkedClass P L) := ⟨B.continuous⟩
  let : ProperlyDiscontinuousSMul (MappingClass P M) (MarkedClass P L) := hProper
  let : T2Space (MarkedClass P L) := F.chart.isEmbedding.t2Space
  let : SecondCountableTopology (MarkedClass P L) := F.chart.isEmbedding.secondCountableTopology
  let : LocallyCompactSpace (PositiveFNDomain g n) := (fnPositiveCone_open g n).locallyCompactSpace
  let : LocallyCompactSpace (MarkedClass P L) := F.chart.isOpenEmbedding.locallyCompactSpace
  let : Nonempty (MarkedClass P L) :=
    ⟨F.chart.symm ⟨(fun _ => 1,0),fun _ => zero_lt_one⟩⟩
  choose U hOpen hCentre hInv hSep using
    (fun x : MarkedClass P L => exists_stabilizer_neighbourhood (K := MappingClass P M) x)
  obtain ⟨S,hCount,hCover⟩ := TopologicalSpace.countable_cover_nhds
    (fun x => (hOpen x).mem_nhds (hCentre x))
  have hCoverPoint (x : MarkedClass P L) : ∃ y ∈ S, x ∈ U y := by
    have h : x ∈ ⋃ (y : MarkedClass P L) (_ : y ∈ S), U y := hCover.symm ▸ mem_univ x
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp h
    exact ⟨y,hy,hxy⟩
  obtain ⟨z,hz,_⟩ := hCoverPoint (Classical.choice inferInstance)
  let : Nonempty S := ⟨⟨z,hz⟩⟩
  let : Countable S := hCount.to_subtype
  obtain ⟨q,hq⟩ := exists_surjective_nat S
  let centre (i : ℕ) := (q i).val
  have hImageCover : (⋃ i, forgetMarking P L '' U (centre i)) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := forgetMarking_surjective (P := P) (L := L) y
    obtain ⟨z,hz,hxz⟩ := hCoverPoint x
    obtain ⟨i,hi⟩ := hq ⟨z,hz⟩
    have hc : centre i = z := congrArg Subtype.val hi
    exact mem_iUnion.mpr ⟨i,x,hc.symm ▸ hxz,rfl⟩
  exact exists_orbifoldMeasureCharts F M B centre (fun i => U (centre i))
    (fun i => hOpen (centre i)) (fun i => hCentre (centre i))
    (fun i => (ProperlyDiscontinuousSMul.finite_stabilizer (centre i)).to_subtype)
    (fun i => hInv (centre i)) (fun i => hSep (centre i))
    (fun i => (isOpenMap_forgetMarking B _ (hOpen (centre i))).measurableSet) hImageCover hPres

end WP.V5.Local.BorderedWP
