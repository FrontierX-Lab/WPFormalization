import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveOrbitProduct
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMeasuredIntegralCuffAction

/-! One original marking acts by a full period in every fixed-length parent slice. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open scoped ENNReal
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


section

variable {R : CofiniteSurfaceGroup} {g n r : ℕ} {P : PeripheralSystem R.val n}
  {E : ReferencePants R P g} (D : MulticurveCutData n r)
  (slot : Fin (pantsDimension g n) ≃ Fin r ⊕ CutFNChildSlot D)

theorem retained_product_integral_marking
    (C₀ : MeasurablePhysicalFNCoordinates E (fun _ => 0))
    (Z : BorderedWP.ZeroSliceIdentification P) (M : GeometricMarkingGroup P)
    (B₀ : BorderedWP.InversePrecompositionAction P (fun _ => 0) M)
    (i : Fin r) (d : ℤ) :
    ∃ k : M.geometricAut,
      NativeIntegralCuffWords (D:=E) (slot.symm (.inl i)) d k.val ∧
      ∀ (L : Fin n → ℝ) (C : MeasurablePhysicalFNCoordinates E L)
        (B : BorderedWP.InversePrecompositionAction P L M)
        (z : BorderedWP.MarkedClass P L),
        let F := C.chart.trans (cutFNPositiveCoordinates D slot)
        F (BorderedWP.move P L B (mappingClassOf P M k⁻¹) z) =
          ((F z).1, ((Pi.single i (d • (F z).1.val i) : Fin r → ℝ) + (F z).2.1,
            (F z).2.2)) := by
  let j := slot.symm (.inl i)
  obtain ⟨k,hk,_⟩ := exists_original_measured_integral_cuff_action C₀ Z M B₀ j d
  refine ⟨k,hk,?_⟩
  intro L C B z
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep z
  change BorderedWP.toMarkedClass ρ = z at hρ
  subst z
  change cutFNPositiveCoordinates D slot (C.chart (BorderedWP.move P L B
    (mappingClassOf P M k⁻¹) (BorderedWP.toMarkedClass ρ))) = _
  rw [original_integral_cuff_words_move_on_bordered_slice C B j d k hk ρ,
    ← C.actualLength ρ j]
  let u := C.chart (BorderedWP.toMarkedClass ρ)
  apply Prod.ext
  · rfl
  apply Prod.ext
  · funext b
    change u.val.2 (slot.symm (.inl b)) +
      (if slot.symm (.inl b) = j then d • u.val.1 j else 0) =
        (Pi.single i (d • u.val.1 j) : Fin r → ℝ) b + u.val.2 (slot.symm (.inl b))
    by_cases h : b = i
    · subst b
      simp [j,add_comm]
    · have hb : slot.symm (.inl b) ≠ j := fun he => h (Sum.inl.inj (slot.symm.injective he))
      simp [hb,Pi.single_eq_of_ne h]
  · funext c
    apply Subtype.ext
    apply Prod.ext
    · rfl
    funext b
    let a := slot.symm (.inr ⟨c,b⟩)
    have ha : a ≠ j := by
      intro he
      have hh := slot.symm.injective he
      cases hh
    change u.val.2 a + (if a = j then d • u.val.1 j else 0) = u.val.2 a
    rw [ite_eq_right ha,add_zero]

end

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
theorem exists_positive_orbit_test_with_physical_periods
    (l : SL2Lift (Deck (R).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hD : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    ∃ (E : ReferencePants (R) P g)
      (slot : Fin p ≃ Fin r ⊕ CutFNChildSlot D),
      (∀ (i : Fin r) (d : ℤ), ∃ k : (S).markingGroup.geometricAut,
        NativeIntegralCuffWords (D:=E) (slot.symm (.inl i)) d k.val ∧
        ∀ (L : Fin n → ℝ) (M : MeasurablePhysicalFNCoordinates E L)
          (B : BorderedWP.InversePrecompositionAction P L (S).markingGroup)
          (z : BorderedWP.MarkedClass P L),
          let F := M.chart.trans (cutFNPositiveCoordinates D slot)
          F (BorderedWP.move P L B (mappingClassOf P (S).markingGroup k⁻¹) z) =
            ((F z).1, ((Pi.single i (d • (F z).1.val i) : Fin r → ℝ) + (F z).2.1,
              (F z).2.2))) ∧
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
  obtain ⟨E,slot,hFace,hRest⟩ :=
    exists_original_orbit_test_on_cut_product W J hg D st l hD hEuler
  obtain ⟨M₀,_⟩ := hFace (fun _ => 0) (fun _ => le_rfl)
  exact ⟨E,slot,retained_product_integral_marking D slot M₀
    (J.typeSource g n hg).family.zero (S).markingGroup
    ((J.typeSource g n hg).family.action (fun _ => 0) (fun _ => le_rfl)), hFace, hRest⟩

end WP.V5.GenuineChildCut
