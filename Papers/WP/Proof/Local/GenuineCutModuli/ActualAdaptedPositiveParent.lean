import Papers.WP.Proof.Local.GenuineCutModuli.PositiveCutFNCoordinateProduct
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMeasuredReferenceFineShape
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedReferencePants
import Papers.WP.Proof.Local.GenuineCutModuli.CutFNCoordinateMeasure
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientCutDescriptor

/-! The measured full parent chart can be chosen to contain the prescribed
coarse cut on every fixed boundary face with physical lengths and the product measure. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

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

private theorem cast_adapted_diagram_for_length_faces {n k k' g : ℕ} (D : MulticurveCutData n k)
    (h : k = k') (hD : D.ConnectedWithin Finset.univ)
    (hPants : ∀ c, D.genus c = 0 ∧ D.boundaryCount c = 3)
    (hEuler : (∑ c, D.genus c) + k + 1 = g + D.components) :
    let E : MulticurveCutData n k' := h ▸ D
    E.ConnectedWithin Finset.univ ∧
    (∀ c, E.genus c = 0 ∧ E.boundaryCount c = 3) ∧
    (∑ c, E.genus c) + k' + 1 = g + E.components := by
  subst k'
  exact ⟨hD,hPants,hEuler⟩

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

set_option maxHeartbeats 1100000 in
-- The argument follows the full cut refinement, including both descriptor isomorphisms.
include J st in
/-- Choose a measured ordinary parent chart whose marked axes give the
desired original cut and the prescribed full pants refinements of its children. -/
theorem exists_adapted_marked_cut_product_on_all_faces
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
        ∀ (ρ : BorderedWP.MarkedRepresentation P L) (i : Fin r),
          (F (BorderedWP.toMarkedClass ρ)).1.val i =
            physicalLength (ρ.val.hom (E.axis (slot.symm (.inl i))).deck)) ∧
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
  have hT (c : Fin D.components) := original_child_pants_descriptor_properties W D st c
  have hCConn := D.refineByChildren_connected (T) hD (fun c => (hT c).1)
  have hZero (c : Fin D.components) (v : Fin ((T) c).components) : ((T) c).genus v = 0 :=
    ((hT c).2.1 v).1
  have hLocal (c : Fin D.components) :
      (kid) c + 1 = D.genus c + ((T) c).components := (hT c).2.2
  have hCEuler := D.refineByChildren_pants_euler (T) hEuler hLocal hZero
  have hCPants := D.refineByChildren_pants (T) (fun v => (hT v).2.1)
  have hDim : (m) = p := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (pantsDimension_cut_add D hg st hEuler).symm
  let C' : MulticurveCutData n p := hDim ▸ (C)
  obtain ⟨hCConn',hCPants',hCEuler'⟩ :=
    cast_adapted_diagram_for_length_faces (C) hDim hCConn hCPants hCEuler
  obtain ⟨E,e,⟨I⟩,hMeasure⟩ :=
    exists_original_measured_reference_of_fine_shape_on_length_faces W J hg l C'
    hCConn' hCPants' hCEuler'
  let slot := e.trans ((finCongr hDim).symm.trans split)
  let F := actualReferencePantsCut (R) l P E
  let j := ((ι).trans (finCongr hDim).toEmbedding).trans e.symm.toEmbedding
  have hi (i : Fin r) : j i = slot.symm (.inl i) := by
    simp [slot,j,MulticurveCutData.refineKeepEdges]
  let a (i : Fin r) := E.axis (slot.symm (.inl i))
  have ha : IsSimpleCut (R).val a :=
    ⟨fun i => E.simple (slot.symm (.inl i)),fun i k h =>
      E.disjoint (slot.symm (.inl i)) (slot.symm (.inl k))
        (fun e' => h (Sum.inl.inj (slot.symm.injective e')))⟩
  have hChildEuler (c : Fin D.components) :
      (∑ v : Fin ((T) c).components, ((T) c).genus v) + (kid) c + 1 =
        D.genus c + ((T) c).components := by
    simp only [hZero,Finset.sum_const_zero,zero_add]
    exact hLocal c
  let K := D.refineByChildren_gluing (T) (fun c => (hT c).1) hChildEuler
  let K' := (K.castFineRank hDim).reindexFineCuffs e
  let hf := actual_reference_native_finite_area (R) l
  let P₀ := peripheralCuspClassEquiv (R).val l P
  let H := nativeOrderedCutGluing l.group F.classes F.injective F.simple F.disjoint hf P₀ j
  let κ := prescribedNativeTuple (R).val l a
  let hκ := prescribedNativeTuple_simple_disjoint (R).val l a ha
  have hClasses : κ = F.classes ∘ j := by
    funext i
    rw [Function.comp_apply,F.class_eq,hi]
    change Classes.classOf l.group (nativePrimitiveAxis (R).val l (a i)) =
      Classes.classOf l.group (axisToNative (R).val l (a i))
    apply (Classes.class_eq_iff l.group _ _).mpr
    refine ⟨1,Or.inl ?_⟩
    simp only [one_mul,inv_one,mul_one]
    rfl
  have hShape := H.coarse_isomorphism (K'.relabelFine I)
  have hCut := original_native_cut_descriptor_tuple_congr l.group κ (F.classes ∘ j) hκ.1
    (F.injective.comp j.injective) hκ.2.1 (fun i => F.simple (j i)) hκ.2.2
    (fun a b h => F.disjoint (j a) (j b) (j.injective.ne h)) hf P₀ hClasses
  refine ⟨E,slot,?_,⟨hDim,e,rfl,⟨I⟩⟩,ha,?_⟩
  · intro L hL
    obtain ⟨M,hM⟩ := hMeasure L hL
    refine ⟨M,hM,?_,?_⟩
    · have hm : MeasurePreserving M.chart M.measure (positiveCoordinateMeasure g n) := by
        refine ⟨M.chart.measurable, ?_⟩
        rw [MeasurablePhysicalFNCoordinates.measure,
          Measure.map_map M.chart.measurable M.chart.symm.measurable]
        simp
      rw [hM] at hm
      exact (cutFNPositiveCoordinates_measurePreserving D slot).comp hm
    · intro ρ i
      exact M.actualLength ρ (slot.symm (.inl i))
  change Nonempty ((cutData l.group κ hκ.1 hκ.2.1 hκ.2.2 hf P₀).Isomorphism D)
  rw [hCut]
  exact hShape

end WP.V5.GenuineChildCut
