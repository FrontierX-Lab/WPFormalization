import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNPhysicalTwistMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceCuffLengthCentres
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCentredFixedFN
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSliceCoordinates
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalMarkedBorelLengths

/-! The genuine ordinary cusped FN chart centered at actual transverse
word length minima on its original marked reference pants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Topology
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.Brownian.BC

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g}

private def zero_bordered_rep (ρ : MarkedRepresentation P) :
    BorderedWP.MarkedRepresentation P (fun _ => 0) :=
  ⟨ρ.val,(BorderedWP.actual_zero_mixedAdmissible_iff P ρ.val).mpr ρ.property⟩

private def marked_to_total_zero (x : MarkedClass P) : TotalMarkedClass P univ :=
  markedSlice P (zeroFace n) ((BorderedWP.actualZeroSliceIdentification P).marked.symm x)

private theorem marked_to_total_zero_rep (ρ : MarkedRepresentation P) :
    marked_to_total_zero (toMarkedClass ρ) =
      markedSlice P (zeroFace n) (BorderedWP.toMarkedClass (zero_bordered_rep ρ)) := by
  apply congrArg (markedSlice P (zeroFace n))
  apply (BorderedWP.actualZeroSliceIdentification P).marked.injective
  rw [Homeomorph.apply_symm_apply,(BorderedWP.actualZeroSliceIdentification P).marked_rep]
  rfl

/-- The length of the true fixed deck word on the original marked cusp surface. -/
def actualMarkedCuspWordLength (d : Deck R.val) (x : MarkedClass P) : ℝ :=
  actual_totalMarkedWordLength P univ d (marked_to_total_zero x)

/-- Direct physical readout of the marked length from the original holonomy. -/
theorem actual_marked_cusp_word_length_rep (d : Deck R.val) (ρ : MarkedRepresentation P) :
    actualMarkedCuspWordLength d (toMarkedClass ρ) = physicalLength (ρ.val.hom d) := by
  unfold actualMarkedCuspWordLength
  rw [marked_to_total_zero_rep]
  rfl

private theorem actual_marked_twist_add (C : ClassicalFNCoordinates D)
    (i : Fin (pantsDimension g n)) (x : MarkedClass P) (s t : ℝ) :
    actualMarkedPhysicalTwist C i (actualMarkedPhysicalTwist C i x s) t =
      actualMarkedPhysicalTwist C i x (s+t) := by
  unfold actualMarkedPhysicalTwist
  simp only [C.chart.apply_symm_apply]
  congr 1
  apply Subtype.ext
  refine Prod.ext rfl (funext fun j => ?_)
  change (C.chart x).val.2 j + (if j = i then s else 0) + (if j = i then t else 0) =
    (C.chart x).val.2 j + (if j = i then s+t else 0)
  split_ifs <;> ring

/-- Any fixed actual transverse words with strict physical centers and
spectator invariance have continuous covariant original center positions. -/
theorem actual_marked_cusp_twist_centres_from_fixed_words (C : ClassicalFNCoordinates D)
    (d : Fin (pantsDimension g n) → Deck R.val)
    (hSpectator : ∀ (i j : Fin (pantsDimension g n)), i ≠ j → ∀ {L : Fin n → ℝ}
      (ρ σ : BorderedWP.MarkedRepresentation P L) (t : ℝ),
      BorderedWP.PhysicalTwistRelation D j ρ σ t →
      physicalLength (σ.val.hom (d i)) = physicalLength (ρ.val.hom (d i)))
    (hActive : ∀ (i : Fin (pantsDimension g n)) {L : Fin n → ℝ}
      (ρ : BorderedWP.MarkedRepresentation P L) (σ : ℝ → BorderedWP.MarkedRepresentation P L),
      (∀ t, BorderedWP.PhysicalTwistRelation D i ρ (σ t) t) →
      ∃ c : ℝ, StrictAntiOn (fun t => physicalLength ((σ t).val.hom (d i))) (Iic c) ∧
        StrictMonoOn (fun t => physicalLength ((σ t).val.hom (d i))) (Ici c))
    (hAx : ∀ (i : Fin (pantsDimension g n)) {L : Fin n → ℝ}
      (ρ : BorderedWP.MarkedRepresentation P L), WP.V5.Local.BasedCarrier.IsAxial (ρ.val.hom (d i))) :
    let I := Fin (pantsDimension g n)
    ∃ q : I → MarkedClass P → ℝ,
      (∀ i, Continuous (q i)) ∧
      (∀ i j x t, q i (actualMarkedPhysicalTwist C j x t) = q i x - if i = j then t else 0) ∧
      ∀ i x,
        let f := fun t : ℝ => actualMarkedCuspWordLength (d i) (actualMarkedPhysicalTwist C i x t)
        StrictAntiOn f (Iic (q i x)) ∧ StrictMonoOn f (Ici (q i x)) := by
  classical
  let I := Fin (pantsDimension g n)
  let length (i : I) := actualMarkedCuspWordLength (d i) (P := P)
  let F (i : I) (p : MarkedClass P × ℝ) := actualMarkedPhysicalTwist C i p.1 p.2
  have hL (i : I) : Continuous (length i) := by
    have h := continuous_actual_totalMarkedWordLength P univ (d i) fun ρ =>
      hAx i (⟨ρ.val.2,ρ.property⟩ : BorderedWP.MarkedRepresentation P ρ.val.1.val)
    exact h.comp ((continuous_markedSlice P (zeroFace n)).comp
      (BorderedWP.actualZeroSliceIdentification P).marked.symm.continuous)
  have hPure (i j : I) (x : MarkedClass P) (t : ℝ) (hij : i ≠ j) :
      length i (F j (x,t)) = length i x := by
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
    obtain ⟨σ,hσ,_⟩ := C.physicalTwists ρ j t
    change length i (actualMarkedPhysicalTwist C j (toMarkedClass ρ) t) = length i (toMarkedClass ρ)
    rw [actual_marked_physical_twist_eq_of_relation C j ρ σ t hσ]
    unfold length
    rw [actual_marked_cusp_word_length_rep,actual_marked_cusp_word_length_rep]
    exact hSpectator i j hij (zero_bordered_rep ρ) (zero_bordered_rep σ) t hσ
  have hCent (i : I) (x : MarkedClass P) : ∃ q : ℝ,
      StrictAntiOn (fun t => length i (F i (x,t))) (Iic q) ∧
        StrictMonoOn (fun t => length i (F i (x,t))) (Ici q) := by
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
    choose σ hσ using fun t : ℝ => (C.physicalTwists ρ i t).exists
    have hE (t : ℝ) :
        length i (F i (toMarkedClass ρ,t)) = physicalLength ((σ t).val.hom (d i)) := by
      change length i (actualMarkedPhysicalTwist C i (toMarkedClass ρ) t) = _
      rw [actual_marked_physical_twist_eq_of_relation C i ρ (σ t) t (hσ t)]
      exact actual_marked_cusp_word_length_rep (d i) (σ t)
    change ∃ q, StrictAntiOn (fun t => length i (F i (toMarkedClass ρ,t))) (Iic q) ∧
      StrictMonoOn (fun t => length i (F i (toMarkedClass ρ,t))) (Ici q)
    rw [funext hE]
    exact hActive i (zero_bordered_rep ρ) (fun t => zero_bordered_rep (σ t)) hσ
  choose q hqL hqR using hCent
  have hMin (i : I) (x : MarkedClass P) (t : ℝ) :
      length i (F i (x,q i x)) ≤ length i (F i (x,t)) := by
    rcases le_or_gt t (q i x) with h | h
    · exact (hqL i x).antitoneOn h (mem_Iic.mpr le_rfl) h
    · exact (hqR i x).monotoneOn (mem_Ici.mpr le_rfl) h.le h.le
  refine ⟨q,fun i => continuous_of_strict_twist_centres
    (fun t => (hL i).comp ((actual_marked_physical_twist_continuous C i).comp
      (continuous_id.prodMk continuous_const))) (hqL i) (hqR i),?_,fun i x => ⟨hqL i x,hqR i x⟩⟩
  intro i j x t
  change q i (F j (x,t)) = q i x - if i = j then t else 0
  have hU := is_unique_minimum_of_strict_twist_centre (hqL i (F j (x,t))) (hqR i (F j (x,t)))
  apply hU.unique (hMin i (F j (x,t)))
  intro s
  by_cases he : i = j
  · subst j
    simp only [ite_true,F,actual_marked_twist_add,show t+(q i x-t)=q i x by ring]
    exact hMin i x (t+s)
  · rw [ite_eq_right he,sub_zero]
    have e₁ : F i (F j (x,t),q i x) = F j (F i (x,q i x),t) :=
      actual_marked_physical_twists_commute C j i x t (q i x)
    have e₂ : F i (F j (x,t),s) = F j (F i (x,s),t) :=
      actual_marked_physical_twists_commute C j i x t s
    rw [e₁,e₂,hPure i j _ _ he,hPure i j _ _ he]
    exact hMin i x s

/-- The fixed original transverse words have unique continuous center
positions, with exact covariance under every original physical twist. -/
theorem actual_marked_cusp_twist_centres (C : ClassicalFNCoordinates D) :
    let I := Fin (pantsDimension g n)
    ∃ (d : I → Deck R.val) (q : I → MarkedClass P → ℝ),
      (∀ i, Continuous (q i)) ∧
      (∀ i j x t, q i (actualMarkedPhysicalTwist C j x t) = q i x - if i = j then t else 0) ∧
      ∀ i x,
        let f := fun t : ℝ => actualMarkedCuspWordLength (d i) (actualMarkedPhysicalTwist C i x t)
        StrictAntiOn f (Iic (q i x)) ∧ StrictMonoOn f (Ici (q i x)) := by
  classical
  obtain ⟨d,hSpectator,hActive,hAx⟩ :=
    original_reference_pants_has_fixed_twist_length_centres_and_axial D
  obtain ⟨q,hq,hCov,hCent⟩ := actual_marked_cusp_twist_centres_from_fixed_words C d hSpectator hActive hAx
  exact ⟨d,q,hq,hCov,hCent⟩

/-- Translating the original physical twist origin by its continuous
covariant center preserves the exact marked FN measure. -/
theorem actual_marked_cusp_fn_chart_with_covariant_centres (C : ClassicalFNCoordinates D)
    (q : Fin (pantsDimension g n) → MarkedClass P → ℝ) (hq : ∀ i, Continuous (q i))
    (hCov : ∀ i j x t, q i (actualMarkedPhysicalTwist C j x t) = q i x - if i = j then t else 0) :
    ∃ F : ClassicalFNCoordinates D, markedFNMeasure F = markedFNMeasure C ∧
      ∀ x, (F.chart x).val = ((C.chart x).val.1,fun i => -q i x) := by
  let I := Fin (pantsDimension g n)
  let o (l : PositiveInternalCuffLengths g n) (i : I) :=
    q i (C.chart.symm (originalZeroTwistCoordinates l))
  have ho : Continuous o := continuous_pi fun i =>
    (hq i).comp (C.chart.symm.continuous.comp continuous_originalZeroTwistCoordinates)
  let Z := BorderedWP.actualZeroSliceIdentification P
  let B := BorderedWP.actualZeroSliceCoordinates C
  let B' := B.withContinuousTwistOrigin o ho
  let F := BorderedWP.cofiniteCoordinatesOfActualZeroSlice B'
  refine ⟨F,actual_marked_fn_measure_independent_twist_origin F C,?_⟩
  intro x
  have h₀ := BorderedWP.ClassicalFNCoordinates.withContinuousTwistOrigin_apply B o ho
    (Z.marked.symm x)
  have hB : B.chart (Z.marked.symm x) = C.chart x := by
    change C.chart (Z.marked (Z.marked.symm x)) = C.chart x
    rw [Z.marked.apply_symm_apply]
  change (F.chart x).val = ((C.chart x).val.1,fun i => -q i x)
  change (F.chart x).val = _ at h₀
  rw [h₀,hB]
  refine Prod.ext rfl (funext fun i => ?_)
  have hA := original_twist_centre_full_coordinate_affine
    (fun p => q i (C.chart.symm p)) i (fun p j t => by
      simpa only [actualMarkedPhysicalTwist,C.chart.apply_symm_apply] using
        hCov i j (C.chart.symm p) t) (C.chart x)
  rw [C.chart.symm_apply_apply] at hA
  change q i x = o (positiveFNInternalLengths (C.chart x)) i - (C.chart x).val.2 i at hA
  change (C.chart x).val.2 i - o (positiveFNInternalLengths (C.chart x)) i = -q i x
  rw [hA,neg_sub]

/-- The genuine centered ordinary chart reads minus the unique physical
center of its fixed true transverse word. Its marked volume is the original one. -/
theorem actual_marked_cusp_centred_fn_chart (C : ClassicalFNCoordinates D) :
    let I := Fin (pantsDimension g n)
    ∃ (F : ClassicalFNCoordinates D) (d : I → Deck R.val) (q : I → MarkedClass P → ℝ),
      (∀ i, Continuous (q i)) ∧ markedFNMeasure F = markedFNMeasure C ∧
      (∀ x, (F.chart x).val = ((C.chart x).val.1,fun i => -q i x)) ∧
      ∀ i x,
        let f := fun t : ℝ => actualMarkedCuspWordLength (d i) (actualMarkedPhysicalTwist C i x t)
        StrictAntiOn f (Iic (q i x)) ∧ StrictMonoOn f (Ici (q i x)) := by
  intro I
  obtain ⟨d,q,hq,hCov,hCent⟩ := actual_marked_cusp_twist_centres C
  obtain ⟨F,hMeasure,hCoord⟩ := actual_marked_cusp_fn_chart_with_covariant_centres C q hq hCov
  exact ⟨F,d,q,hq,hMeasure,hCoord,hCent⟩

end WP.V5.Brownian.BC
