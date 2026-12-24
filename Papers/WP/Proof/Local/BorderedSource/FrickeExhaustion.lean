import Papers.WP.Proof.Local.BorderedSource.TotalFaces
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Compactness.Lindelof

/-! Exhaustion along actual fixed-external-length FN charts and the continuity
needed to extend it to the full mixed face. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
namespace WP.V5.Local.BorderedSource
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Statements
open WP.V5.Local.WPSource

variable {R : CofiniteSurfaceGroup} {n g : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))

/-- The actual forgetful map between both varying-length quotients. -/
def totalForgetMarking : TotalMarkedClass P Z → TotalModuli P Z :=
  Quot.lift (Quot.mk _) (by
    rintro ρ η ⟨hL,c,hc⟩
    apply Quot.sound
    exact ⟨hL,1,geometricMarkingChange_one P,c,by simpa using hc⟩)

theorem continuous_totalForgetMarking : Continuous (totalForgetMarking P Z) :=
  continuous_quot_lift _ continuous_quot_mk

theorem surjective_totalForgetMarking : Function.Surjective (totalForgetMarking P Z) := by
  intro m
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep m
  exact ⟨Quot.mk _ ρ,rfl⟩

private theorem positiveFN_sigmaCompact : SigmaCompactSpace (PositiveFNDomain g n) := by
  let : LocallyCompactSpace (PositiveFNDomain g n) := IsOpen.locallyCompactSpace (by
    unfold fnPositiveCone
    rw [show {p : FNCoordinateSpace g n | ∀ i, 0 < p.1 i} =
        ⋂ i, {p | 0 < p.1 i} by ext p; simp]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_fst))
  infer_instance

/-- The finite set of strictly positive labelled lengths is exactly the
positive orthant of the fixed external zero-pattern face. -/
private def positiveExternalLengths :
    LengthFace n Z ≃ₜ ({i : Fin n // i ∉ Z} → Set.Ioi (0 : ℝ)) := by
  classical
  let lift (f : {i : Fin n // i ∉ Z} → Set.Ioi (0 : ℝ)) (i : Fin n) : ℝ :=
    if hi : i ∈ Z then 0 else (f ⟨i,hi⟩).val
  refine {
    toFun := fun L i => ⟨L.val i,(L.property i).2 i.property⟩
    invFun := fun f => ⟨lift f,?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro i
    constructor
    · intro hi
      simp [lift,hi]
    · intro hi
      rw [show lift f i = (f ⟨i,hi⟩).val by simp [lift,hi]]
      exact (f ⟨i,hi⟩).property
  · intro L
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ Z
    · simp [lift,hi,(L.property i).1 hi]
    · simp [lift,hi]
  · intro f
    funext i
    apply Subtype.ext
    simp [lift,i.property]
  · exact continuous_pi fun i => ((continuous_apply i.val).comp continuous_subtype_val).subtype_mk _
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    by_cases hi : i ∈ Z
    · simpa [lift,hi] using
        (continuous_const : Continuous (fun _ : {i : Fin n // i ∉ Z} → Set.Ioi (0 : ℝ) => (0 : ℝ)))
    · simpa [lift,hi,Function.comp_def] using
        (continuous_subtype_val.comp (continuous_apply (⟨i,hi⟩ : {i : Fin n // i ∉ Z})))

theorem lengthFace_sigmaCompact : SigmaCompactSpace (LengthFace n Z) := by
  let : LocallyCompactSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  let e := positiveExternalLengths Z
  apply isSigmaCompact_univ_iff.mp
  rw [← e.symm.surjective.range_eq]
  exact isSigmaCompact_range e.symm.continuous

/-- The actual raw fixed-face holonomy locus has a countable topological
basis in its declared evaluation topology. -/
theorem secondCountable_totalRepresentation : SecondCountableTopology (TotalRepresentation P Z) := by
  have h : IsInducing (fun ρ : FN.Representation R => (ρ.hom : Deck R.val → PSL2)) := ⟨rfl⟩
  have : SecondCountableTopology (FN.Representation R) := h.secondCountableTopology
  have : SecondCountableTopology (LengthFace n Z) := inferInstance
  have : SecondCountableTopology (LengthFace n Z × FN.Representation R) := inferInstance
  let f (q : TotalRepresentation P Z) : LengthFace n Z × FN.Representation R := q.val
  exact (show IsInducing f from ⟨rfl⟩).secondCountableTopology


/-- The true quotient of the raw countable-basis locus is Lindelöf.
This uses continuity of the actual projection. -/
theorem lindelof_totalModuli : LindelofSpace (TotalModuli P Z) := by
  let : SecondCountableTopology (TotalRepresentation P Z) := secondCountable_totalRepresentation P Z
  exact inferInstanceAs (LindelofSpace (Quot (@TotalMarkingOrbit R n P Z)))

/-- The existing ordinary FN chart gives the original fixed-length locus
a nested compact cover. It also exhausts the exact fixed-length image in
the varying-length holonomy quotient. -/
theorem fixed_length_fricke_compact_exhaustion (L : LengthFace n Z)
    {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L.val) :
    ∃ K : ℕ → Set (TotalModuli P Z), Monotone K ∧ (∀ j, IsCompact (K j)) ∧
      (⋃ j, K j) = range (moduliSlice P L) := by
  let := positiveFN_sigmaCompact (g := g) (n := n)
  let f : PositiveFNDomain g n → TotalModuli P Z :=
    totalForgetMarking P Z ∘ markedSlice P L ∘ F.chart.symm
  have hF : Continuous f :=
    (continuous_totalForgetMarking P Z).comp ((continuous_markedSlice P L).comp F.chart.symm.continuous)
  refine ⟨(fun j => f '' compactCovering (PositiveFNDomain g n) j), ?_, ?_, ?_⟩
  · intro i j h
    exact image_mono (compactCovering_subset _ h)
  · intro j
    exact (isCompact_compactCovering _ j).image hF
  · rw [← image_iUnion, iUnion_compactCovering, image_univ]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      let y := F.chart.symm x
      obtain ⟨ρ,hρ⟩ := Quot.exists_rep y
      refine ⟨BorderedWP.toModuli ρ,?_⟩
      change totalForgetMarking P Z (markedSlice P L (Quot.mk _ ρ)) =
        totalForgetMarking P Z (markedSlice P L y)
      rw [hρ]
    · rintro _ ⟨x,rfl⟩
      obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
      refine ⟨F.chart (BorderedWP.toMarkedClass ρ),?_⟩
      simp only [f,Function.comp_apply,Homeomorph.symm_apply_apply]
      rfl

/-- Ordinary Hausdorff σ-compactness of the actual fixed-face moduli gives
the precise nested compact measurable screens used in (X.1). -/
theorem total_fricke_exhaustion_of_sigmaCompact_topology
    [T2Space (TotalModuli P Z)] [SigmaCompactSpace (TotalModuli P Z)] :
    ∃ K : ℕ → Set (TotalModuli P Z), Monotone K ∧
      (∀ j, IsCompact (K j) ∧ MeasurableSet (K j)) ∧ (⋃ j, K j) = univ := by
  refine ⟨compactCovering (TotalModuli P Z), ?_, ?_, iUnion_compactCovering _⟩
  · intro i j h
    exact compactCovering_subset _ h
  · intro j
    have h := isCompact_compactCovering (TotalModuli P Z) j
    exact ⟨h,h.isClosed.measurableSet⟩

/-- In the original quotient topology it suffices to establish local
compactness and Hausdorffness. The countable cover is then automatic. -/
theorem total_fricke_exhaustion_of_locallyCompact_topology
    [T2Space (TotalModuli P Z)] [LocallyCompactSpace (TotalModuli P Z)] :
    ∃ K : ℕ → Set (TotalModuli P Z), Monotone K ∧
      (∀ j, IsCompact (K j) ∧ MeasurableSet (K j)) ∧ (⋃ j, K j) = univ := by
  let : LindelofSpace (TotalModuli P Z) := lindelof_totalModuli P Z
  have : SigmaCompactSpace (TotalModuli P Z) := by
    choose K hK hN using fun x : TotalModuli P Z => exists_compact_mem_nhds x
    obtain ⟨s,hCount,hCover⟩ := countable_cover_nhds hN
    refine SigmaCompactSpace.of_countable _ (hCount.image K)
      (forall_mem_image.2 fun x _ => hK x) ?_
    rwa [sUnion_image]
  exact total_fricke_exhaustion_of_sigmaCompact_topology P Z

/-- Forgetting the marking preserves the length controls. The whole mixed
face has a nested compact Borel cover once the inverse of the actual joint
coordinate chart is continuous and the original unmarked quotient is Hausdorff. -/
theorem total_fricke_exhaustion_of_joint_regular_topology
    [T2Space (TotalModuli P Z)]
    (chart : TotalMarkedClass P Z ≃ᵐ LengthFace n Z × PositiveFNDomain g n)
    (hChart : Continuous chart.symm) :
    ∃ K : ℕ → Set (TotalModuli P Z), Monotone K ∧
      (∀ j, IsCompact (K j) ∧ MeasurableSet (K j)) ∧ (⋃ j, K j) = univ := by
  let := positiveFN_sigmaCompact (g := g) (n := n)
  let := lengthFace_sigmaCompact Z
  let A := LengthFace n Z × PositiveFNDomain g n
  let f : A → TotalModuli P Z := totalForgetMarking P Z ∘ chart.symm
  have hF : Continuous f := (continuous_totalForgetMarking P Z).comp hChart
  have hS : Function.Surjective f := (surjective_totalForgetMarking P Z).comp chart.symm.surjective
  let : SigmaCompactSpace (TotalModuli P Z) := by
    apply isSigmaCompact_univ_iff.mp
    rw [← hS.range_eq]
    exact isSigmaCompact_range hF
  exact total_fricke_exhaustion_of_sigmaCompact_topology P Z

end WP.V5.Local.BorderedSource
