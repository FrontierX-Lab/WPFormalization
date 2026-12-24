import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMeasuredReferenceFineShape
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalPantsLengthCover
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientCutDescriptor
import Papers.WP.Proof.Geometry.ActualOrderedCutReindex
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualBorderedMarkingAction

/-! Actual finite measured pants charts on every original boundary-length
slice. The framed graph changes retain the original marked WP measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.MarkedReference
open WP.V5.Local.CutTree WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal
open WP.V5.Local.WordMinimum WP.V5.Local.CoreEndsDictionary
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut
open WP.V5.Local.CoreMarking (physicalLength_conjugate physicalLength_inv)

private theorem measurable_pants_matched_lengths
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    {M : GeometricMarkingGroup P} (B : BorderedWP.InversePrecompositionAction P L M)
    {D : ReferencePants R P g} (F : MeasurablePhysicalFNCoordinates D L)
    (ρ : BorderedWP.MarkedRepresentation P L) (a : Fin (pantsDimension g n) → PSLAxis R.val)
    (k : MappingClass P M)
    (hk : ∀ i, k • referenceWordClass (D.axis i).deck = referenceWordClass (a i).deck) :
    ∃ x : BorderedWP.MarkedClass P L, BorderedWP.forgetMarking P L x = BorderedWP.toModuli ρ ∧
      ∀ i, (F.chart x).val.1 i = physicalLength (ρ.val.hom (a i).deck) := by
  have hSurj : Function.Surjective (mappingClassOf P M) := by
    let : M.inner.Normal := M.inner_normal
    exact QuotientGroup.mk'_surjective M.inner
  obtain ⟨s,rfl⟩ := hSurj k
  let σ : BorderedWP.MarkedRepresentation P L :=
    ⟨BorderedWP.precompose P L s⁻¹ ρ,B.admissible s⁻¹ ρ⟩
  let x := BorderedWP.toMarkedClass σ
  have hMove : B.action.smul (mappingClassOf P M s⁻¹) (BorderedWP.toMarkedClass ρ) = x :=
    B.on_representatives s⁻¹ ρ
  have hOrbit := (B.orbit_fibres (BorderedWP.toMarkedClass ρ) x).mpr
    ⟨mappingClassOf P M s⁻¹,hMove⟩
  refine ⟨x,hOrbit.symm,?_⟩
  intro i
  rw [F.actualLength σ]
  change physicalLength (ρ.val.hom (s.val ((D.axis i).deck))) = _
  have hm := hk i
  rw [markingClassOf_referenceWordClass,referenceWordClass_eq_iff] at hm
  obtain ⟨c,hc | hc⟩ := hm
  · rw [hc,map_mul,map_mul,map_inv,physicalLength_conjugate]
  · rw [hc,map_mul,map_mul,map_inv,map_inv,physicalLength_conjugate,physicalLength_inv]

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
  {g n : ℕ} (st : WP.Stable g n)

local notation "S" => W.typeData g n st
local notation "R" => ClassicalWPTypeSource.reference (W.typeData g n st)
local notation "P" => ClassicalWPTypeSource.referencePeripheral (W.typeData g n st)
local notation "M" => ClassicalWPTypeSource.markingGroup (W.typeData g n st)
local notation "p" => pantsDimension g n
local notation "Γ" => Subtype.val (ClassicalWPTypeSource.reference (W.typeData g n st))
local notation "native" l:max D:max => originalReferencePantsNativeDescriptor l D

private theorem reference_axes_reordered_simple (D : ReferencePants R P g) (e : Fin p ≃ Fin p) :
    IsSimpleCut Γ (D.axis ∘ e) :=
  ⟨fun i => D.simple (e i),fun i j h => D.disjoint (e i) (e j) (e.injective.ne h)⟩

private theorem native_reference_descriptor_reordered_axes
    (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) (e : Fin p ≃ Fin p) :
    Nonempty (((native l D).reindexFineCuffs e).Isomorphism
      (originalReferencePantsDescriptor (S) l (D.axis ∘ e)
        (reference_axes_reordered_simple W st D e))) := by
  let C := actualReferencePantsCut R l P D
  let f := C.classes
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv Γ l P
  let f' := f ∘ e
  let hι := C.injective.comp e.injective
  let hS i := C.simple (e i)
  let hD i j (hij : i ≠ j) := C.disjoint (e i) (e j) (e.injective.ne hij)
  let V := nativeOrderedReindexVertex l.group f C.injective C.simple C.disjoint hf β e
  have hI : ((native l D).reindexFineCuffs e).Isomorphism (cutData l.group f' hι hS hD hf β) := by
    refine ⟨V,fun _ => false,?_,?_,?_⟩
    · exact native_ordered_reindex_vertex_genus l.group f C.injective C.simple C.disjoint hf β e
    · exact native_ordered_reindex_vertex_cusp l.group f C.injective C.simple C.disjoint hf β e
    · intro i j
      exact native_ordered_reindex_vertex_half_side l.group f C.injective C.simple C.disjoint
        hf β e i j
  let a := D.axis ∘ e
  let ha := reference_axes_reordered_simple W st D e
  let κ := prescribedNativeTuple Γ l a
  let hκ := prescribedNativeTuple_simple_disjoint Γ l a ha
  have hEq : κ = f' := by
    funext i
    rw [show f' i = C.classes (e i) from rfl,C.class_eq]
    change Classes.classOf l.group (nativePrimitiveAxis Γ l (a i)) =
      Classes.classOf l.group (axisToNative Γ l (D.axis (e i)))
    apply (Classes.class_eq_iff l.group _ _).mpr
    exact ⟨1,Or.inl (by simp only [one_mul,inv_one,mul_one]; rfl)⟩
  have hCut := original_native_cut_descriptor_tuple_congr l.group κ f' hκ.1 hι
    hκ.2.1 hS hκ.2.2 hD hf β hEq
  change Nonempty (((native l D).reindexFineCuffs e).Isomorphism
    (cutData l.group κ hκ.1 hκ.2.1 hκ.2.2 hf β))
  rw [hCut]
  exact ⟨hI⟩

private theorem original_reordered_pants_reference_match
    (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D E : ReferencePants R P g) (e : Fin p ≃ Fin p)
    (h : (native l E).Isomorphism ((native l D).reindexFineCuffs e)) :
    ∃ k : MappingClass P M, ∀ i,
      k • referenceWordClass (E.axis i).deck = referenceWordClass (D.axis (e i)).deck := by
  obtain ⟨hE⟩ := native_reference_descriptor_reordered_axes W st l E (Equiv.refl _)
  obtain ⟨hD⟩ := native_reference_descriptor_reordered_axes W st l D e
  have hId : (native l E).reindexFineCuffs (Equiv.refl _) = native l E := by
    generalize native l E = K
    cases K
    rfl
  rw [hId] at hE
  have hIso := hE.symm.trans (h.trans hD)
  exact original_reference_tuples_same_orbit_of_native_cut_isomorphism W S l
    (E.axis ∘ Equiv.refl _) (D.axis ∘ e)
    (reference_axes_reordered_simple W st E (Equiv.refl _))
    (reference_axes_reordered_simple W st D e) hIso

include J in
/-- A uniformly bounded actual simple pants decomposition on each marked
representation gives finite mass of its original orbifold measure. All
charts in the finite cover are constructed from the original WP source. -/
theorem actual_bordered_mass_finite_of_uniform_pants_bound_on_length_face
    (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (B : BorderedWP.InversePrecompositionAction P L M) {ν : Measure (BorderedWP.Moduli P L)}
    (O : BorderedWP.OrbifoldMeasureCharts P ((J.typeSource g n st).family.coordinates L hL) M B ν)
    (bound : ℝ)
    (hUniform : ∀ ρ : BorderedWP.MarkedRepresentation P L,
      ∃ a : Fin p → PSLAxis Γ, IsSimpleCut Γ a ∧
        ∀ i, physicalLength (ρ.val.hom (a i).deck) ≤ bound) :
    ν Set.univ ≠ ⊤ := by
  classical
  obtain ⟨I,hFinite,Q,hCat⟩ := exists_finite_original_reference_pants_catalogue W S l
  let : Finite I := hFinite
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv Γ l P
  have hGeom := actual_reference_geometricGenus R l hf P (ClassicalWPTypeSource.pants S)
  have hMeasure (j : I) : ∃ (E : ReferencePants R P g) (e : Fin p ≃ Fin p),
      Nonempty ((native l E).Isomorphism ((native l (Q j)).reindexFineCuffs e)) ∧
      ∀ (T : Fin n → ℝ) (hT : ∀ i, 0 ≤ T i),
        ∃ C : MeasurablePhysicalFNCoordinates E T,
          C.measure = BorderedWP.markedFNMeasure
            ((J.typeSource g n st).family.coordinates T hT) := by
    let C := actualReferencePantsCut R l P (Q j)
    have hConn : (native l (Q j)).ConnectedWithin Finset.univ :=
      cut_connected l.group C.classes C.injective C.simple C.disjoint hf β
    have hPants (c : Fin (native l (Q j)).components) :
        (native l (Q j)).genus c = 0 ∧ (native l (Q j)).boundaryCount c = 3 := by
      have h := actual_pants_cut_boundaryCount_eq_three l.group C.classes C.injective C.simple
        C.disjoint hf β st rfl C.component_count C.component_topology c
      exact ⟨h.2,h.1⟩
    have hEuler := cut_euler l.group C.classes C.injective C.simple C.disjoint hf β
    change (∑ c, (native l (Q j)).genus c) + p + 1 =
      CompleteFiniteType.geometricGenus l.group hf + (native l (Q j)).components at hEuler
    rw [hGeom] at hEuler
    exact exists_original_measured_reference_of_fine_shape_on_length_faces W J st l
      (native l (Q j)) hConn hPants hEuler
  choose E e hIso hMeasure using hMeasure
  let C (j : I) := Classical.choose (hMeasure j L hL)
  let C₀ (j : I) := Classical.choose (hMeasure j (fun _ => 0) (fun _ => le_rfl))
  let Z := (J.typeSource g n st).family.zero
  let B₀ := BorderedWP.actualBorderedInversePrecompositionAction P (fun _ => 0) M
  refine BorderedWP.actual_bordered_orbifold_measure_finite_of_measurable_pants_cover
    ((J.typeSource g n st).family.coordinates L hL) O E C₀ C Z B₀ (fun _ => bound) (fun j =>
      Classical.choose_spec (hMeasure j L hL)) ?_
  intro q
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep q
  obtain ⟨a,ha,hLen⟩ := hUniform ρ
  obtain ⟨j,k,hk⟩ := hCat a ha
  obtain ⟨s,hs⟩ := original_reordered_pants_reference_match W st l (Q j) (E j) (e j) (hIso j).some
  have hWord (i : Fin p) :
      (k*s) • referenceWordClass ((E j).axis i).deck = referenceWordClass (a (e j i)).deck := by
    rw [mul_smul,hs,hk]
  obtain ⟨x,hx,hRead⟩ := measurable_pants_matched_lengths B (C j) ρ (a ∘ e j) (k*s) hWord
  exact ⟨j,x,hx,fun i => (hRead i).trans_le (hLen (e j i))⟩

end WP.V5.GenuineChildCut
