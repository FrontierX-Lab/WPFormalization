import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalMarkedFrickeGlobalSection
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BorderedRelabelCoordinateFibre
import Papers.WP.Proof.Local.BorderedSource.SliceSource
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! A single measurable family of original marked twist origins and the
true physical waist motions give the joint FN measurable equivalence. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped BigOperators

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal

/-- The positive lengths of the literal internal cuffs of the reference
pants decomposition. -/
abbrev PositiveInternalCuffLengths (g n : ℕ) :=
  {x : Fin (pantsDimension g n) → ℝ // ∀ j, 0 < x j}

private theorem actual_lengthFace_standardBorel {n : ℕ} (Z : Set (Fin n)) :
    StandardBorelSpace (LengthFace n Z) := by
  classical
  let W : Set (Fin n → ℝ) := {L | ∀ i, (i ∈ Z → L i = 0) ∧ (i ∉ Z → 0 < L i)}
  let U (i : Fin n) : Set (Fin n → ℝ) :=
    if i ∈ Z then {L | L i = 0} else {L | 0 < L i}
  have hU (i : Fin n) : MeasurableSet (U i) := by
    have hEval : Continuous (fun L : Fin n → ℝ => L i) := continuous_apply i
    by_cases hi : i ∈ Z
    · simpa only [U, ite_eq_left hi] using (isClosed_eq hEval continuous_const).measurableSet
    · simpa only [U, ite_eq_right hi] using (isOpen_lt continuous_const hEval).measurableSet
  have hW : W = ⋂ i, U i := by
    ext L
    simp only [W, mem_ofPred_eq, mem_iInter]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ Z <;> simp [U, hi]
  change StandardBorelSpace W
  rw [hW]
  exact (MeasurableSet.iInter hU).standardBorel

private theorem actual_markedSlice_injective {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) {Z : Set (Fin n)} (L : LengthFace n Z) :
    Function.Injective (markedSlice P L) := by
  intro x y h
  obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
  obtain ⟨σ, rfl⟩ := Quot.exists_rep y
  have h' : totalMarkedProjection P Z ⟨(L, ρ.val), ρ.property⟩ =
      totalMarkedProjection P Z ⟨(L, σ.val), σ.property⟩ := h
  obtain ⟨_, c, hc⟩ := (totalMarkedClass_rep_eq_iff P Z _ _).mp h'
  exact Quot.sound ⟨c, hc⟩

private def applyPhysicalCuffTwists {I X : Type*} (move : I → X × ℝ → X)
    (is : List I) (x : X) (t : I → ℝ) : X :=
  is.foldl (fun z i => move i (z, t i)) x

private theorem measurable_applyPhysicalCuffTwists {T I X : Type*}
    [MeasurableSpace T] [MeasurableSpace X]
    {move : I → X × ℝ → X} (hMove : ∀ i, Measurable (move i))
    (is : List I) {x : T → X} (hx : Measurable x)
    {t : T → I → ℝ} (ht : ∀ i, Measurable (fun p => t p i)) :
    Measurable (fun p => applyPhysicalCuffTwists move is (x p) (t p)) := by
  induction is generalizing x with
  | nil => exact hx
  | cons i is ih => exact ih ((hMove i).comp (hx.prodMk (ht i)))

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs}

local notation "I" => Fin (pantsDimension g n)
local notation "P" => S.referencePeripheral

private theorem actual_apply_physical_cuff_twists_readout
    (D : ClassicalBorderedTypeSource S) (Z : Set (Fin n))
    (F : I → TotalMarkedClass P Z × ℝ → TotalMarkedClass P Z)
    (hRead : ∀ i (L : LengthFace n Z) (ρ σ : BorderedWP.MarkedRepresentation P L.val) (t : ℝ),
      BorderedWP.PhysicalTwistRelation S.pants i ρ σ t →
        F i (markedSlice P L (BorderedWP.toMarkedClass ρ), t) =
          markedSlice P L (BorderedWP.toMarkedClass σ))
    (L : LengthFace n Z) (is : List I) (x : BorderedWP.MarkedClass P L.val) (t : I → ℝ) :
    ∃ y : BorderedWP.MarkedClass P L.val,
      applyPhysicalCuffTwists F is (markedSlice P L x) t = markedSlice P L y ∧
        let c := (D.family.coordinates L.val L.nonnegative).chart
        (c y).val.1 = (c x).val.1 ∧ ∀ j : I,
          (c y).val.2 j = (c x).val.2 j +
            (is.map (fun i => if j = i then t i else 0)).sum := by
  let C := D.family.coordinates L.val L.nonnegative
  classical
  induction is generalizing x with
  | nil => exact ⟨x, rfl, rfl, fun _ => (add_zero _).symm⟩
  | cons i is ih =>
    obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
    obtain ⟨σ, hσ, _⟩ := C.physicalTwists ρ i (t i)
    obtain ⟨y, hy, hLen, hTwist⟩ := ih (BorderedWP.toMarkedClass σ)
    have hStep := C.actualTwist ρ σ i (t i) hσ
    have hStepLen := congrArg (fun p : FNCoordinateSpace g n => p.1) hStep
    have hLengthStep : (C.chart (BorderedWP.toMarkedClass σ)).val.1 =
        (C.chart (BorderedWP.toMarkedClass ρ)).val.1 := hStepLen
    refine ⟨y, ?_, hLen.trans hLengthStep, ?_⟩
    · change applyPhysicalCuffTwists F is
        (F i (markedSlice P L (BorderedWP.toMarkedClass ρ), t i)) t = markedSlice P L y
      rw [hRead i L ρ σ (t i) hσ]
      exact hy
    · intro j
      change (C.chart y).val.2 j = (C.chart (BorderedWP.toMarkedClass ρ)).val.2 j + _
      rw [hTwist j]
      have h := congrArg (fun p : FNCoordinateSpace g n => p.2 j) hStep
      change (C.chart (BorderedWP.toMarkedClass σ)).val.2 j =
        (C.chart (BorderedWP.toMarkedClass ρ)).val.2 j + (if j = i then t i else 0) at h
      rw [h, List.map_cons, List.sum_cons, add_assoc]

/-- The actual positive internal lengths, one Borel family of true marked
twist origins, and the true measured waist motions give the original
joint chart. The inverse is Borel by the Lusin--Souslin theorem. -/
theorem exists_original_joint_FN_equiv_of_borel_anchored_cuff_twists
    (D : ClassicalBorderedTypeSource S) (Z : Set (Fin n))
    (s : ∀ L : LengthFace n Z, PositiveInternalCuffLengths g n →
      BorderedWP.MarkedClass P L.val)
    (hsMeasurable : Measurable (fun p : LengthFace n Z × PositiveInternalCuffLengths g n =>
      markedSlice P p.1 (s p.1 p.2)))
    (hsOrigin : ∀ L x, (D.family.coordinates L.val L.nonnegative).chart (s L x) =
      (⟨(x.val, 0), x.property⟩ : PositiveFNDomain g n))
    (F : I → TotalMarkedClass P Z × ℝ → TotalMarkedClass P Z) (hF : ∀ i, Measurable (F i))
    (hRead : ∀ i (L : LengthFace n Z) (ρ σ : BorderedWP.MarkedRepresentation P L.val) (t : ℝ),
      BorderedWP.PhysicalTwistRelation S.pants i ρ σ t →
        F i (markedSlice P L (BorderedWP.toMarkedClass ρ), t) =
          markedSlice P L (BorderedWP.toMarkedClass σ)) :
    ∃ e : TotalMarkedClass P Z ≃ᵐ LengthFace n Z × PositiveFNDomain g n,
      ∀ (L : LengthFace n Z) (x : BorderedWP.MarkedClass P L.val), e (markedSlice P L x) =
        (L, (D.family.coordinates L.val L.nonnegative).chart x) := by
  classical
  let T := LengthFace n Z × PositiveFNDomain g n
  let X := TotalMarkedClass P Z
  let b (p : T) : PositiveInternalCuffLengths g n := ⟨p.2.val.1, p.2.property⟩
  let move (p : T) : X :=
    applyPhysicalCuffTwists F (List.finRange _) (markedSlice P p.1 (s p.1 (b p))) p.2.val.2
  have hb : Measurable b :=
    (measurable_fst.comp (measurable_subtype_coe.comp measurable_snd)).subtype_mk
  have hB : Measurable (fun p : T => markedSlice P p.1 (s p.1 (b p))) :=
    hsMeasurable.comp (measurable_fst.prodMk hb)
  have hMove : Measurable move := measurable_applyPhysicalCuffTwists hF _ hB
    (fun i => (measurable_pi_apply i).comp (measurable_snd.comp
      (measurable_subtype_coe.comp measurable_snd)))
  have hExact (L : LengthFace n Z) (p : PositiveFNDomain g n) :
      move (L, p) = markedSlice P L ((D.family.coordinates L.val L.nonnegative).chart.symm p) := by
    obtain ⟨y, hy, hLen, hTw⟩ := actual_apply_physical_cuff_twists_readout D Z F hRead L
      (List.finRange _) (s L (b (L, p))) p.val.2
    have hY : (D.family.coordinates L.val L.nonnegative).chart y = p := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · simpa only [hsOrigin] using hLen
      · funext j
        have hh := hTw j
        rw [hsOrigin] at hh
        change _ = 0 + _ at hh
        rw [zero_add, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] at hh
        rw [hh]
        simp
    rw [(D.family.coordinates L.val L.nonnegative).chart.symm_apply_eq.mpr hY.symm]
    exact hy
  have hLength (L : LengthFace n Z) (p : PositiveFNDomain g n) :
      totalMarkedLength P Z (move (L, p)) = L := by
    rw [hExact]
    obtain ⟨ρ, hρ⟩ := Quot.exists_rep ((D.family.coordinates L.val L.nonnegative).chart.symm p)
    rw [← hρ]
    rfl
  have hBij : Function.Bijective move := by
    constructor
    · rintro ⟨L, p⟩ ⟨L', p'⟩ hp
      have hLL' : L = L' := (hLength L p).symm.trans ((congrArg (totalMarkedLength P Z) hp).trans
        (hLength L' p'))
      subst L'
      rw [hExact, hExact] at hp
      exact Prod.ext rfl
        ((D.family.coordinates L.val L.nonnegative).chart.symm.injective
          (actual_markedSlice_injective P L hp))
    · intro x
      obtain ⟨L, p, rfl⟩ := totalMarkedClass_exists_slice P Z x
      exact ⟨(L, (D.family.coordinates L.val L.nonnegative).chart p), by
        rw [hExact, Homeomorph.symm_apply_apply]⟩
  let : StandardBorelSpace (LengthFace n Z) := actual_lengthFace_standardBorel Z
  let : StandardBorelSpace (PositiveFNDomain g n) :=
    (fnPositiveCone_open g n).measurableSet.standardBorel
  let : StandardBorelSpace T := inferInstance
  obtain ⟨_, hEmbedded⟩ := exists_embedding_actual_totalMarkedFricke P Z
  let : SecondCountableTopology (TotalRepresentation P Z) := secondCountable_totalRepresentation P Z
  let : SecondCountableTopology X := hEmbedded.secondCountableTopology
  let : T2Space X := actual_totalMarkedFricke_t2Space P Z
  let hEmb : MeasurableEmbedding move := hMove.measurableEmbedding hBij.injective
  let E := Equiv.ofBijective move hBij
  have hInv : Measurable E.symm := by
    intro U hU
    rw [← E.image_eq_preimage_symm]
    exact hEmb.measurableSet_image.mpr hU
  let e : T ≃ᵐ X := ⟨E, hMove, hInv⟩
  refine ⟨e.symm, ?_⟩
  intro L x
  apply e.injective
  rw [MeasurableEquiv.apply_symm_apply]
  let C := (D.family.coordinates L.val L.nonnegative).chart
  exact (congrArg (markedSlice P L) (C.symm_apply_apply x).symm).trans
    (hExact L (C x)).symm

end WP.V5.Local.BorderedSource
