import Papers.WP.Proof.Local.GenuineCutModuli.ActualAdaptedPositiveParent
import Papers.WP.Proof.Local.BorderedSource.ActualPlanarOrbitCells

/-! Unnormalized reference length tests on actual cut product cells. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.BorderedSource
open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP
section
variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} {M : GeometricMarkingGroup P} {Y : ReferencePants R P g}
  {F : ClassicalFNCoordinates Y L} {B : InversePrecompositionAction P L M}
  {ν : Measure (Moduli P L)} (O : OrbifoldMeasureCharts P F M B ν)


theorem fixed_integral_physical_cell_change {X : Type*} [MeasurableSpace X]
    (K : BorderedWP.MarkedClass P L ≃ᵐ X) (μ : Measure X)
    (hK : MeasurePreserving K (BorderedWP.markedFNMeasure F) μ)
    (f : Moduli P L → ℝ≥0∞) (hf : Measurable f) :
    let π := forgetMarking P L
    let U := fun i => π '' O.domain i
    (∫⁻ x, f x ∂ν) = ∑' i : ℕ,
      (Nat.card (actualStabilizer P L B (O.centre i)) : ℝ≥0∞)⁻¹ *
        ∫⁻ x in K.symm ⁻¹' ((π ⁻¹' disjointed U i) ∩ O.domain i), f (π (K.symm x)) ∂μ := by
  dsimp only
  let π := forgetMarking P L
  let images := fun j => π '' O.domain j
  have hp : Measurable π := measurable_forgetMarking P L
  have hd : ∀ i, MeasurableSet (disjointed images i) :=
    MeasurableSet.disjointed O.image_measurable
  have hc : (⋃ i, disjointed images i) = univ := by
    rw [iUnion_disjointed]
    exact O.cover
  have he := lintegral_iUnion (μ := ν) hd (disjoint_disjointed images) f
  rw [hc, Measure.restrict_univ] at he
  rw [he]
  apply tsum_congr
  intro i
  have hsub : disjointed images i ⊆ images i := disjointed_subset _ _
  have h : ν.restrict (disjointed images i) =
      (ν.restrict (images i)).restrict (disjointed images i) := by
    rw [Measure.restrict_restrict (hd i), inter_eq_left.mpr hsub]
  have hmeas := (hd i).preimage hp
  have hU := (O.domain_open i).measurableSet
  have hν := O.measure_eq i
  change ν.restrict (images i) = _ at hν
  rw [h, hν, Measure.restrict_smul, lintegral_smul_measure,
    setLIntegral_map (hd i) hf hp, Measure.restrict_restrict hmeas]
  have heq : μ.map K.symm = BorderedWP.markedFNMeasure F := by
    rw [← hK.map_eq, Measure.map_map K.symm.measurable K.measurable]
    simp
  have hcomp : Measurable (fun x => f (π x)) := hf.comp hp
  rw [← heq, smul_eq_mul, setLIntegral_map (hmeas.inter hU) hcomp K.symm.measurable]

end
end WP.V5.Local.BorderedSource

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.MarkedReference
open WP.V5.Local.CutTree WP.V5.Local.WordMinimum WP.V5.Local.CoreEndsDictionary
open WP.V5.BoundaryRelabelProposal WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
  {g n r : ℕ} (hg : Stable g n)
  (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

local notation "S" => W.typeData g n hg
local notation "R" => (S).reference
local notation "P" => (S).referencePeripheral
local notation "p" => pantsDimension g n
local notation "kid" => fun c : Fin D.components => pantsDimension (D.genus c) (D.boundaryCount c)
local notation "T" => originalChildPantsDescriptor W D st
local notation "C" => D.refineByChildren (T)
local notation "m" => r + Fintype.card (D.ChildEdges (k := kid))
local notation "ι" => D.refineKeepEdges (k := kid)

local notation "split" => (finSumFinEquiv.symm.trans
  ((Equiv.refl (Fin r)).sumCongr (Fintype.equivFin (D.ChildEdges (k := kid))).symm))

set_option maxHeartbeats 1400000 in
-- Keep the original geometric witnesses while changing the integral on every quotient cell.
include J st in
theorem exists_original_orbit_test_on_cut_product
    (l : SL2Lift (Deck (R).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hD : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    ∃ (E : ReferencePants (R) P g)
      (slot : Fin p ≃ Fin r ⊕ CutFNChildSlot D),
      (∀ (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i),
        ∃ M : MeasurablePhysicalFNCoordinates E L,
        let μ := BorderedWP.markedFNMeasure ((J.typeSource g n hg).family.coordinates L hL)
        let F := M.chart.trans (cutFNPositiveCoordinates D slot)
        M.measure = μ ∧
        MeasurePreserving F μ (positiveLengthMeasure.prod (volume.prod
          (Measure.pi fun c => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)))) ∧
        (∀ (ρ : BorderedWP.MarkedRepresentation P L) (i : Fin r),
          (F (BorderedWP.toMarkedClass ρ)).1.val i =
            physicalLength (ρ.val.hom (E.axis (slot.symm (.inl i))).deck)) ∧
        ∀ (b : Deck (R).val) (φ : ℝ → ℝ≥0∞), Measurable φ →
          let O := (J.typeSource g n hg).family.charts L hL
          let B := (J.typeSource g n hg).family.action L hL
          let π := BorderedWP.forgetMarking P L
          let U := fun i => π '' O.domain i
          let f := referenceOrbitLengthTest (L:=L) (S).markingGroup b φ
          let ν := (J.typeSource g n hg).family.measure L hL
          let ω : Measure (PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D)) :=
            positiveLengthMeasure.prod (volume.prod
            (Measure.pi fun c => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)))
          (∫⁻ X, f X ∂ν) = ∑' i : ℕ,
            (Nat.card (BorderedWP.actualStabilizer P L B (O.centre i)) : ℝ≥0∞)⁻¹ *
              ∫⁻ x in F.symm ⁻¹' ((π ⁻¹' disjointed U i) ∩ O.domain i),
                f (π (F.symm x)) ∂ω) ∧
      (∃ (hRank : m = p) (e : Fin p ≃ Fin p),
        slot = e.trans ((finCongr hRank).symm.trans split) ∧
        Nonempty ((originalReferencePantsNativeDescriptor l E).Isomorphism
          ((hRank ▸ C).reindexFineCuffs e))) ∧
      let a (i : Fin r) := E.axis (slot.symm (.inl i))
      ∃ ha : IsSimpleCut (R).val a,
        let κ := prescribedNativeTuple (R).val l a
        let hκ := prescribedNativeTuple_simple_disjoint (R).val l a ha
        let hf := actual_reference_native_finite_area (R) l
        let P₀ := peripheralCuspClassEquiv (R).val l P
        Nonempty ((cutData l.group κ hκ.1 hκ.2.1 hκ.2.2 hf P₀).Isomorphism D) := by
  obtain ⟨E,slot,hFace,hFine,hCoarse⟩ :=
    exists_adapted_marked_cut_product_on_all_faces W J hg D st l hD hEuler
  refine ⟨E,slot,?_,hFine,hCoarse⟩
  intro L hL
  obtain ⟨M,hμ,hF,hLen⟩ := hFace L hL
  refine ⟨M,hμ,hF,hLen,?_⟩
  intro b φ hφ
  exact fixed_integral_physical_cell_change ((J.typeSource g n hg).family.charts L hL)
    _ _ hF _ (referenceOrbitLengthTest_measurable_fixed (S).markingGroup b hL φ hφ)

end WP.V5.GenuineChildCut
