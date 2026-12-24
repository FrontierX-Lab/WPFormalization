import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionDivisorFlatCechCover
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorSectionVanishing

/-! A finite affine cover of the original family over a local ring can be
chosen so at most one open meets a given Cartier section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Set
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (k : Fin n)

private abbrev X := F.prestable.curve
private abbrev σ := F.prestable.marks k
private abbrev M := actualSingleMarkDivisorLine F k
private abbrev t := actualSingleMarkDivisorSection F k

omit [IsLocalRing R] in
private theorem actualDivisorSection_restrict_isIso_off_mark (U : (X F).Opens)
    (hU : Disjoint (U : Set (X F)) (Set.range (σ F k))) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map (t F k)) := by
  apply (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback U.ι) (t F k)).mpr
  apply actualSingleMarkDivisorSection_pullback_isIso_off_range F k U.ι
  rwa [Scheme.Opens.range_ι]

omit [IsLocalRing R] in
/-- The original ground-module sections are identified by the Cartier
section on every open disjoint from its original marked divisor. -/
theorem actualSingleMarkDivisorSection_sections_bijective_off_mark (U : (X F).Opens)
    (hU : Disjoint (U : Set (X F)) (Set.range (σ F k))) :
    Function.Bijective (((affineGroundModuleSheafFunctor F.prestable.projection).map
      (t F k)).hom.app (op U)) := by
  let a := (Scheme.Modules.restrictFunctor U.ι).map (t F k)
  let : IsIso a := actualDivisorSection_restrict_isIso_off_mark F k U hU
  let E := Scheme.Modules.toPresheaf U.toScheme
  let φ := (E.map a).app (op (⊤ : U.toScheme.Opens))
  have hφ := (ConcreteCategory.isIso_iff_bijective φ).mp inferInstance
  change Function.Bijective ((t F k).app (U.ι ''ᵁ (⊤ : U.toScheme.Opens))) at hφ
  change Function.Bijective ((t F k).app U)
  rwa [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι] at hφ

set_option maxHeartbeats 1250000 in
-- The finite cover is enumerated as a set of affine opens, so its distinguished open cannot repeat.
/-- Every pair of different affine opens in this cover has literal
intersection disjoint from the original marked section. -/
theorem exists_actualSingleMarkDivisor_exclusiveAffineFrames :
    ∃ (m : ℕ) (U : Fin m → (X F).Opens),
      iSup U = ⊤ ∧ (∀ i, IsAffineOpen (U i)) ∧
      (∀ i, Nonempty ((M F k).restrict (U i).ι ≅ unit (U i).toScheme)) ∧
      ∀ i j : Fin m, i ≠ j →
        Disjoint ((U i ⊓ U j : (X F).Opens) : Set (X F)) (Set.range (σ F k)) := by
  classical
  let : IsProper F.prestable.projection := F.prestable.proper
  let : CompactSpace (X F) := QuasiCompact.compactSpace_of_compactSpace F.prestable.projection
  let : IsClosedImmersion (σ F k) := stableMarked_section_isClosedImmersion F k
  obtain ⟨A,hA,⟨eA⟩⟩ := actualSingleMarkDivisorLine_locallyTrivial_over_any_base F k
    (σ F k (IsLocalRing.closedPoint R))
  have hσ : (σ F k) ⁻¹ᵁ A.val = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem (σ F k) hA
  have hRange : Set.range (σ F k) ⊆ (A.val : Set (X F)) := by
    rintro x ⟨b,rfl⟩
    change b ∈ (σ F k) ⁻¹ᵁ A.val
    rw [hσ]
    trivial
  let B := actualSectionComplement (σ F k)
  let J := {U : (X F).affineOpens // U = A ∨ U.val ≤ B}
  let V (i : J) := i.val.val
  have hCov : (Set.univ : Set (X F)) ⊆ ⋃ i : J, (V i : Set (X F)) := by
    intro x _
    by_cases hx : x ∈ A.val
    · exact mem_iUnion.mpr ⟨⟨A,Or.inl rfl⟩,hx⟩
    have hxB : x ∈ B := fun hx' => hx (hRange hx')
    obtain ⟨W,hW,hxW,hWB⟩ := exists_isAffineOpen_mem_and_subset hxB
    exact mem_iUnion.mpr ⟨⟨⟨W,hW⟩,Or.inr hWB⟩,hxW⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover
    (fun i : J => (V i : Set (X F))) (fun i => (V i).isOpen) hCov
  let m := Fintype.card ↥T
  let e := (Fintype.equivFin ↥T).symm
  let W (i : Fin m) := V (e i).val
  have hOff (i : Fin m) (hi : (e i).val.val.val ≤ B) :
      Disjoint (W i : Set (X F)) (Set.range (σ F k)) :=
    Set.disjoint_left.mpr (fun _ hz hm => hi hz hm)
  refine ⟨m,W,?_,fun i => (e i).val.val.property,?_,?_⟩
  · apply top_unique
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hT hx)
    obtain ⟨hjT,hjW⟩ := mem_iUnion.mp hj
    exact Opens.mem_iSup.mpr ⟨e.symm ⟨j,hjT⟩,by simpa [W] using hjW⟩
  · intro i
    rcases (e i).val.property with h | h
    · change Nonempty ((M F k).restrict (e i).val.val.val.ι ≅ unit (e i).val.val.val.toScheme)
      rw [h]
      exact ⟨eA⟩
    · let : IsIso ((Scheme.Modules.restrictFunctor (W i).ι).map (t F k)) :=
        actualDivisorSection_restrict_isIso_off_mark F k (W i) (hOff i h)
      exact ⟨(asIso ((Scheme.Modules.restrictFunctor (W i).ι).map (t F k))).symm ≪≫
        Scheme.Modules.restrictUnitIso (W i).ι⟩
  · intro i j hij
    rcases (e i).val.property with hi | hi
    · rcases (e j).val.property with hj | hj
      · exact (hij (e.injective (Subtype.ext (Subtype.ext (hi.trans hj.symm))))).elim
      · exact (hOff j hj).mono_left inf_le_right
    · exact (hOff i hi).mono_left inf_le_left

end WP.AlgebraicGeometry.MarkedCurves
