import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveLattice
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceChamberCoordinates
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedRelativeChildKernel

/-! The same surjective child restriction controls every fixed parent slice. -/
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

local notation "kidS" v:max => W.typeData (D.genus v) (D.boundaryCount v) (st v)
local notation "ChildGroup" => ∀ v : Fin D.components,
  MappingClass (kidS v).referencePeripheral (kidS v).markingGroup
local notation "Aut" => (S).markingGroup
local notation "Stab" E:max slot:max =>
  referenceOrderedOrientedStabilizer Aut (fun i : Fin r => (E).axis ((slot).symm (.inl i)))
local notation "shift" slot:max z:max u:max =>
  ((z).1,fun d => (z).2 d + ∑ i : Fin r,
    if (slot).symm (.inl i) = d then ((u) i : ℝ)*(z).1 ((slot).symm (.inl i)) else 0)

def ExactPositiveRestriction (E : ReferencePants (R) P g)
    (slot : Fin p ≃ Fin r ⊕ CutFNChildSlot D) (φ : Stab E slot →* (ChildGroup)) : Prop :=
  Surjective φ ∧
    ∀ (L : Fin n → ℝ) (Y : MeasurablePhysicalFNCoordinates E L)
      (B : BorderedWP.InversePrecompositionAction P L Aut),
    let X := BorderedWP.MarkedRepresentation P L
    let read := fun ρ : X => (Y.chart (BorderedWP.toMarkedClass ρ)).val
    let act := fun (k : Stab E slot) (ρ : X) =>
      (Y.chart (BorderedWP.move P L B k.val.val (BorderedWP.toMarkedClass ρ))).val
    (∀ u : Fin r → ℤ, ∃ k : Stab E slot, φ k = 1 ∧ ∀ ρ : X,
      act k ρ = shift slot (read ρ) u) ∧
    ∀ k : Stab E slot, φ k = 1 → ∃ u : Fin r → ℤ,
      (∀ ρ : X, act k ρ = shift slot (read ρ) u) ∧
      ∀ k' : Stab E slot, φ k' = 1 → ∀ ρ : X, act k' ρ = shift slot (read ρ) u → k = k'

set_option maxHeartbeats 1800000 in
-- The native chamber markings are transported across the actual cut isomorphism.
set_option maxRecDepth 5500 in
-- The two presentations of the stabilizer involve nested subgroup actions.
include J in
theorem exists_positive_exact_child_restriction
    (l : SL2Lift (Deck (R).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (i₀ : Fin r) (E : ReferencePants (R) P g)
    (slot : Fin p ≃ Fin r ⊕ CutFNChildSlot D)
    (Y₀ : MeasurablePhysicalFNCoordinates E (fun _ => 0))
    (ha : IsSimpleCut (R).val (fun i : Fin r => E.axis (slot.symm (.inl i))))
    (hShape :
      let a (i : Fin r) := E.axis (slot.symm (.inl i))
      let κ := prescribedNativeTuple (R).val l a
      let hκ := prescribedNativeTuple_simple_disjoint (R).val l a ha
      let hf := actual_reference_native_finite_area (R) l
      let P₀ := peripheralCuspClassEquiv (R).val l P
      Nonempty ((cutData l.group κ hκ.1 hκ.2.1 hκ.2.2 hf P₀).Isomorphism D)) :
    ∃ φ : Stab E slot →* (ChildGroup), ExactPositiveRestriction W hg D st E slot φ := by
  classical
  let j : Fin r ↪ Fin p := ⟨fun i => slot.symm (.inl i),
    fun _ _ h => Sum.inl.inj (slot.symm.injective h)⟩
  let a (i : Fin r) := E.axis (j i)
  let F := actualReferencePantsCut (R) l P E
  let hf := actual_reference_native_finite_area (R) l
  let P₀ := peripheralCuspClassEquiv (R).val l P
  let κ := prescribedNativeTuple (R).val l a
  let hκ := prescribedNativeTuple_simple_disjoint (R).val l a ha
  have hClasses : κ = F.classes ∘ j := by
    funext i
    rw [Function.comp_apply,F.class_eq]
    change Classes.classOf l.group (nativePrimitiveAxis (R).val l (a i)) =
      Classes.classOf l.group (axisToNative (R).val l (a i))
    apply (Classes.class_eq_iff l.group _ _).mpr
    refine ⟨1,Or.inl ?_⟩
    simp only [one_mul,inv_one,mul_one]
    rfl
  let τ := F.classes ∘ j
  let hi := F.injective.comp j.injective
  let hs := fun i : Fin r => F.simple (j i)
  let hd := fun (i k : Fin r) h => F.disjoint (j i) (j k) (j.injective.ne h)
  let Q := cutData l.group τ hi hs hd hf P₀
  have hCut := original_native_cut_descriptor_tuple_congr l.group κ τ hκ.1
    hi hκ.2.1 hs hκ.2.2 hd hf P₀ hClasses
  change Nonempty ((cutData l.group κ hκ.1 hκ.2.1 hκ.2.2 hf P₀).Isomorphism D) at hShape
  rw [hCut] at hShape
  obtain ⟨I⟩ := hShape
  have hInitial (c : Fin Q.components) :=
    exists_original_reference_chamber_coordinates_reindex J (R) l τ hi hs hd hf P c
      (st (I.vertexEquiv c)) (I.genus_eq c).symm (I.boundaryIndexEquiv c)
  choose M _ _ _ _ using hInitial
  obtain ⟨ψ,hψ,hNon,hKer,_⟩ :=
    exists_original_adapted_relative_child_kernel W (R) l P Aut τ hi hs hd hf i₀ D st I M
  let Z := (J.typeSource g n hg).family.zero
  let B₀ := (J.typeSource g n hg).family.action (fun _ => 0) (fun _ => le_rfl)
  obtain ⟨e,he,_⟩ :=
    exists_positive_adapted_ambient_kernel_periods l E Y₀ Y₀ Z Aut B₀ B₀ j ψ i₀ hNon hKer
  refine ⟨ψ.comp e.toMonoidHom,hψ.comp e.surjective,?_⟩
  intro L Y B
  obtain ⟨e',he',h⟩ :=
    exists_positive_adapted_ambient_kernel_periods l E Y₀ Y Z Aut B₀ B j ψ i₀ hNon hKer
  have heq : e' = e := by
    ext k
    exact (he' k).trans (he k).symm
  rw [heq] at h
  exact h

set_option maxHeartbeats 1400000 in
-- Keep the original geometric witnesses while changing the integral on every quotient cell.
include J st in
theorem exists_positive_orbit_test_with_exact_restriction
    (l : SL2Lift (Deck (R).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (i₀ : Fin r) (hD : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    ∃ (E : ReferencePants (R) P g)
      (slot : Fin p ≃ Fin r ⊕ CutFNChildSlot D),
      (∃ φ : Stab E slot →* (ChildGroup), ExactPositiveRestriction W hg D st E slot φ) ∧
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
  obtain ⟨E,slot,ht,hFace,hFine,ha,hShape⟩ :=
    exists_positive_orbit_test_with_physical_periods W J hg D st l hD hEuler
  obtain ⟨Y₀,_⟩ := hFace (fun _ => 0) (fun _ => le_rfl)
  exact ⟨E,slot,exists_positive_exact_child_restriction W J hg D st l i₀ E slot Y₀ ha hShape,
    ht,hFace,hFine,ha,hShape⟩

end WP.V5.GenuineChildCut
