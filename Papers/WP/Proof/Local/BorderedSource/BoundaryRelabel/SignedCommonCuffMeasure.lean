import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.TwistOriginMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FNCuffBaseEquiv
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BorderedRelabelCoordinateFibre

/-! Changing the labels, orientations, or origins of the same physical
cuffs preserves the complete marked Fenchel–Nielsen measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation

private abbrev CuffVector (g n : ℕ) := Fin (pantsDimension g n) → ℝ

private def cuffPermutation {ι : Type*} (e : Equiv.Perm ι) : (ι → ℝ) ≃ₜ (ι → ℝ) :=
  (Homeomorph.piCongrLeft (Y := fun _ : ι => ℝ) e).symm

private theorem cuffPermutation_apply {ι : Type*} (e : Equiv.Perm ι) (x : ι → ℝ) (i : ι) :
    cuffPermutation e x i = x (e i) := rfl

private theorem cuffPermutation_measurePreserving {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) :
    MeasurePreserving (cuffPermutation e) := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e
  exact h.symm (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e)

private def realCuffSign (s : ℝ) : ℝ ≃ₜ ℝ :=
  if s = 1 then Homeomorph.refl ℝ else Homeomorph.neg ℝ

private theorem realCuffSign_apply (s x : ℝ) (hs : s = 1 ∨ s = -1) :
    realCuffSign s x = s*x := by
  rcases hs with rfl | rfl
  · simp [realCuffSign]
  · rw [realCuffSign,ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)]
    change -x = -1*x
    exact (neg_one_mul x).symm

private theorem realCuffSign_measurePreserving (s : ℝ) :
    MeasurePreserving (realCuffSign s) := by
  by_cases h : s = 1
  · simpa only [realCuffSign,ite_eq_left h,Homeomorph.refl_apply] using
      (MeasurePreserving.id (volume : Measure ℝ))
  · rw [realCuffSign,ite_eq_right h]
    exact Measure.measurePreserving_neg (volume : Measure ℝ)

private def signedCuffPermutation {ι : Type*} (e : Equiv.Perm ι) (sign : ι → ℝ) :
    (ι → ℝ) ≃ₜ (ι → ℝ) :=
  (cuffPermutation e).trans (Homeomorph.piCongrRight fun i => realCuffSign (sign i))

private theorem signedCuffPermutation_apply {ι : Type*} (e : Equiv.Perm ι) (sign : ι → ℝ)
    (hSign : ∀ i, sign i = 1 ∨ sign i = -1) (x : ι → ℝ) (i : ι) :
    signedCuffPermutation e sign x i = sign i * x (e i) :=
  realCuffSign_apply _ _ (hSign i)

private theorem signedCuffPermutation_measurePreserving {ι : Type*} [Fintype ι]
    (e : Equiv.Perm ι) (sign : ι → ℝ) : MeasurePreserving (signedCuffPermutation e sign) :=
  (volume_preserving_pi (fun i => realCuffSign_measurePreserving (sign i))).comp
    (cuffPermutation_measurePreserving e)

private def signedFNCoordinates {g n : ℕ} (e : Equiv.Perm (Fin (pantsDimension g n)))
    (sign : CuffVector g n) : FNCoordinateSpace g n ≃ₜ FNCoordinateSpace g n :=
  (cuffPermutation e).prodCongr (signedCuffPermutation e sign)

private theorem signedFNCoordinates_mem {g n : ℕ} (e : Equiv.Perm (Fin (pantsDimension g n)))
    (sign : CuffVector g n) (x : FNCoordinateSpace g n) :
    signedFNCoordinates e sign x ∈ fnPositiveCone g n ↔ x ∈ fnPositiveCone g n := by
  change (∀ i, 0 < x.1 (e i)) ↔ ∀ i, 0 < x.1 i
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact h j
  · intro h i
    exact h (e i)

/-- The original FN length coordinates are permuted, while each twist
is permuted and independently multiplied by its orientation sign. -/
def signedPositiveFNCoordinates {g n : ℕ} (e : Equiv.Perm (Fin (pantsDimension g n)))
    (sign : CuffVector g n) : PositiveFNDomain g n ≃ₜ PositiveFNDomain g n :=
  let A := signedFNCoordinates e sign
  { toFun := fun p => ⟨A p.val,(signedFNCoordinates_mem e sign _).mpr p.property⟩
    invFun := fun p => ⟨A.symm p.val,(signedFNCoordinates_mem e sign _).mp
      (by rw [show signedFNCoordinates e sign (A.symm p.val) = p.val from A.apply_symm_apply _]
          exact p.property)⟩
    left_inv := fun p => Subtype.ext (A.symm_apply_apply p.val)
    right_inv := fun p => Subtype.ext (A.apply_symm_apply p.val)
    continuous_toFun := (A.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (A.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

theorem signedPositiveFNCoordinates_apply {g n : ℕ} (e : Equiv.Perm (Fin (pantsDimension g n)))
    (sign : CuffVector g n) (hSign : ∀ i, sign i = 1 ∨ sign i = -1)
    (p : PositiveFNDomain g n) :
    (signedPositiveFNCoordinates e sign p).val =
      (p.val.1 ∘ e,fun i => sign i * p.val.2 (e i)) :=
  Prod.ext rfl (funext fun i => signedCuffPermutation_apply e sign hSign p.val.2 i)

/-- A signed cuff permutation preserves the original restricted
coordinate Lebesgue measure. -/
theorem signedPositiveFNCoordinates_measurePreserving {g n : ℕ}
    (e : Equiv.Perm (Fin (pantsDimension g n))) (sign : CuffVector g n) :
    MeasurePreserving (signedPositiveFNCoordinates e sign)
      (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n) := by
  let A := signedFNCoordinates e sign
  let a := signedPositiveFNCoordinates e sign
  let U := fnPositiveCone g n
  have hU : MeasurableSet U := (fnPositiveCone_open g n).measurableSet
  have hA : MeasurePreserving A (volume : Measure (FNCoordinateSpace g n)) volume :=
    (cuffPermutation_measurePreserving e).prod (signedCuffPermutation_measurePreserving e sign)
  have hPre : A ⁻¹' U = U := Set.ext (signedFNCoordinates_mem e sign)
  have hM := hA.restrict_preimage hU
  rw [hPre] at hM
  have hEmb := MeasurableEmbedding.subtype_coe hU
  have hVal : (Subtype.val : PositiveFNDomain g n → FNCoordinateSpace g n) ∘ a = A ∘ Subtype.val :=
    rfl
  refine ⟨a.continuous.measurable,?_⟩
  apply hEmb.map_injective
  rw [Measure.map_map hEmb.measurable a.continuous.measurable,hVal,
    ←Measure.map_map hA.measurable hEmb.measurable,
    positiveCoordinateMeasure_map g n]
  exact hM.map_eq

private theorem cuffTwist_single_apply {g n : ℕ} (i : Fin (pantsDimension g n))
    (p : PositiveFNDomain g n) (t : ℝ) :
    borderedFNTwistCoordinate i p t =
      ⟨(p.val.1,p.val.2+(Pi.single i t : CuffVector g n)),p.property⟩ := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext j
  change p.val.2 j + (if j=i then t else 0) = p.val.2 j + (Pi.single i t : CuffVector g n) j
  by_cases h : j = i <;> simp [h]

/-- A measurable coordinate equivalence preserving every length and commuting
with the actual translation of each twist preserves the full measure. -/
theorem positiveCoordinateMeasure_preserved_of_measurable_cuff_twists {g n : ℕ}
    (f : PositiveFNDomain g n ≃ᵐ PositiveFNDomain g n)
    (hLength : ∀ p, (f p).val.1 = p.val.1)
    (hTwist : ∀ p i t, f (borderedFNTwistCoordinate i p t) = borderedFNTwistCoordinate i (f p) t) :
    MeasurePreserving f (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n) := by
  classical
  let E := CuffVector g n
  let U : Set E := {x | ∀ i, 0 < x i}
  have hCone : fnPositiveCone g n = U ×ˢ (univ : Set E) := by
    ext x
    exact ⟨fun hx => ⟨hx,mem_univ _⟩,And.left⟩
  let m : Measure E := volume.restrict U
  let F := coordinateMapExtend f
  have hF : Measurable F := by
    have he : (measurableCoordinateExtension f : FNCoordinateSpace g n → _) = F :=
      funext (measurableCoordinateExtension_apply f)
    exact he ▸ (measurableCoordinateExtension f).measurable
  have hBase (x : E) : (F (x,0)).1 = x := by
    by_cases hx : (x,(0 : E)) ∈ fnPositiveCone g n
    · change (coordinateMapExtend f (x,0)).1 = _
      rw [coordinateMapExtend,dite_eq_left hx]
      exact hLength ⟨(x,0),hx⟩
    · change (coordinateMapExtend f (x,0)).1 = _
      rw [coordinateMapExtend,dite_eq_right hx]
  have hBaseMeasure : MeasurePreserving (fun x => (F (x,0)).1) m m := by
    rw [funext hBase]
    exact MeasurePreserving.id _
  have hCov (x s : E) (i : Fin (pantsDimension g n)) (t : ℝ) :
      F (x,s+Pi.single i t) = ((F (x,s)).1,(F (x,s)).2+Pi.single i t) := by
    have hMem : (x,s+Pi.single i t) ∈ fnPositiveCone g n ↔
        (x,s) ∈ fnPositiveCone g n := Iff.rfl
    by_cases hx : (x,s) ∈ fnPositiveCone g n
    · change coordinateMapExtend f (x,s+Pi.single i t) =
        ((coordinateMapExtend f (x,s)).1,(coordinateMapExtend f (x,s)).2+Pi.single i t)
      rw [coordinateMapExtend,dite_eq_left (hMem.mpr hx),coordinateMapExtend,dite_eq_left hx]
      have h := hTwist ⟨(x,s),hx⟩ i t
      rw [cuffTwist_single_apply,cuffTwist_single_apply] at h
      exact congrArg Subtype.val h
    · change coordinateMapExtend f (x,s+Pi.single i t) =
        ((coordinateMapExtend f (x,s)).1,(coordinateMapExtend f (x,s)).2+Pi.single i t)
      rw [coordinateMapExtend,dite_eq_right (fun h => hx (hMem.mp h)),
        coordinateMapExtend,dite_eq_right hx]
  have hMap := measurePreserving_of_common_cuff_twist_covariance m m F hF hCov hBaseMeasure
  have hRestrict : (volume : Measure (FNCoordinateSpace g n)).restrict (fnPositiveCone g n) =
      m.prod volume := by
    rw [hCone]
    exact (Measure.restrict_prod_eq_prod_univ U).symm
  have hEmb := MeasurableEmbedding.subtype_coe (fnPositiveCone_open g n).measurableSet
  have hComp : (Subtype.val : PositiveFNDomain g n → E × E) ∘ f = F ∘ Subtype.val := by
    funext p
    simp [F,coordinateMapExtend,p.property]
  refine ⟨f.measurable,?_⟩
  apply hEmb.map_injective
  rw [Measure.map_map hEmb.measurable f.measurable,hComp,
    ←Measure.map_map hF hEmb.measurable,positiveCoordinateMeasure_map g n,hRestrict]
  exact hMap.map_eq

/-- A coordinate homeomorphism preserving all original lengths and
commuting with their physical twists preserves the original measure. -/
theorem positiveCoordinateMeasure_preserved_of_all_cuff_twists {g n : ℕ}
    (f : PositiveFNDomain g n ≃ₜ PositiveFNDomain g n)
    (hLength : ∀ p, (f p).val.1 = p.val.1)
    (hTwist : ∀ p i t, f (borderedFNTwistCoordinate i p t) = borderedFNTwistCoordinate i (f p) t) :
    MeasurePreserving f (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n) :=
  positiveCoordinateMeasure_preserved_of_measurable_cuff_twists f.toMeasurableEquiv hLength hTwist

private theorem signedPositiveFNCoordinates_twist {g n : ℕ}
    (e : Equiv.Perm (Fin (pantsDimension g n))) (sign : CuffVector g n)
    (hSign : ∀ i, sign i = 1 ∨ sign i = -1) (p : PositiveFNDomain g n)
    (i : Fin (pantsDimension g n)) (t : ℝ) :
    signedPositiveFNCoordinates e sign (borderedFNTwistCoordinate i p t) =
      borderedFNTwistCoordinate (e.symm i) (signedPositiveFNCoordinates e sign p)
        (sign (e.symm i) * t) := by
  apply Subtype.ext
  rw [signedPositiveFNCoordinates_apply _ _ hSign]
  refine Prod.ext rfl ?_
  funext j
  change sign j * (p.val.2 (e j) + if e j=i then t else 0) =
    (signedPositiveFNCoordinates e sign p).val.2 j +
      (if j = e.symm i then sign (e.symm i) * t else 0)
  rw [signedPositiveFNCoordinates_apply _ _ hSign]
  by_cases hj : j = e.symm i
  · subst j
    simp only [Equiv.apply_symm_apply,ite_true,mul_add]
  · have hE : e j ≠ i := fun he => hj (e.eq_symm_apply.mpr he)
    simp only [ite_eq_right hE,ite_eq_right hj,add_zero]

/-- Same-cuff coordinate relabelling with independent twist orientation
and measurable twist-origin changes preserves the original volume. -/
theorem positiveCoordinateMeasure_preserved_of_signed_measurable_cuffs {g n : ℕ}
    (f : PositiveFNDomain g n ≃ᵐ PositiveFNDomain g n)
    (e : Equiv.Perm (Fin (pantsDimension g n))) (sign : CuffVector g n)
    (hSign : ∀ i, sign i = 1 ∨ sign i = -1)
    (hLength : ∀ p, (f p).val.1 = p.val.1 ∘ e)
    (hTwist : ∀ p i t, f (borderedFNTwistCoordinate i p t) =
      borderedFNTwistCoordinate (e.symm i) (f p) (sign (e.symm i) * t)) :
    MeasurePreserving f (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n) := by
  let a := signedPositiveFNCoordinates e sign
  let k := f.trans a.symm.toMeasurableEquiv
  have ha (p : PositiveFNDomain g n) : a (k p) = f p := a.apply_symm_apply _
  have hKL (p : PositiveFNDomain g n) : (k p).val.1 = p.val.1 := by
    have h := congrArg (fun q : PositiveFNDomain g n => q.val.1) (ha p)
    rw [signedPositiveFNCoordinates_apply _ _ hSign,hLength] at h
    exact e.surjective.injective_comp_right h
  have hKT (p : PositiveFNDomain g n) (i : Fin (pantsDimension g n)) (t : ℝ) :
      k (borderedFNTwistCoordinate i p t) = borderedFNTwistCoordinate i (k p) t := by
    apply a.injective
    rw [ha,hTwist]
    change borderedFNTwistCoordinate (e.symm i) (f p) (sign (e.symm i) * t) =
      signedPositiveFNCoordinates e sign (borderedFNTwistCoordinate i (k p) t)
    rw [signedPositiveFNCoordinates_twist _ _ hSign]
    exact congrArg
      (fun q => borderedFNTwistCoordinate (e.symm i) q (sign (e.symm i) * t)) (ha p).symm
  have hk := positiveCoordinateMeasure_preserved_of_measurable_cuff_twists k hKL hKT
  have h := (signedPositiveFNCoordinates_measurePreserving e sign).comp hk
  rw [show (signedPositiveFNCoordinates e sign : PositiveFNDomain g n → _) ∘ k = f from funext ha]
    at h
  exact h

/-- Same-cuff coordinate relabelling with independent twist orientation
and measurable twist-origin changes preserves the original volume. -/
theorem positiveCoordinateMeasure_preserved_of_signed_common_cuffs {g n : ℕ}
    (f : PositiveFNDomain g n ≃ₜ PositiveFNDomain g n)
    (e : Equiv.Perm (Fin (pantsDimension g n))) (sign : CuffVector g n)
    (hSign : ∀ i, sign i = 1 ∨ sign i = -1)
    (hLength : ∀ p, (f p).val.1 = p.val.1 ∘ e)
    (hTwist : ∀ p i t, f (borderedFNTwistCoordinate i p t) =
      borderedFNTwistCoordinate (e.symm i) (f p) (sign (e.symm i) * t)) :
    MeasurePreserving f (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n) :=
  positiveCoordinateMeasure_preserved_of_signed_measurable_cuffs f.toMeasurableEquiv e sign hSign hLength hTwist

/-- Same-decomposition physical cuff transport preserves the complete
marked WP measure, for different original boundary tuples and for every
permutation and orientation of those same cuffs. -/
theorem bordered_markedFNMeasure_preserved_of_signed_common_cuffs
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D₀ D₁ : ReferencePants R P g} {L₀ L₁ : Fin n → ℝ}
    (C₀ : BorderedWP.ClassicalFNCoordinates D₀ L₀)
    (C₁ : BorderedWP.ClassicalFNCoordinates D₁ L₁)
    (T : BorderedWP.MarkedClass P L₀ ≃ₜ BorderedWP.MarkedClass P L₁)
    (move : BorderedWP.MarkedRepresentation P L₀ → BorderedWP.MarkedRepresentation P L₁)
    (hMove : ∀ rho, T (BorderedWP.toMarkedClass rho) = BorderedWP.toMarkedClass (move rho))
    (e : Equiv.Perm (Fin (pantsDimension g n))) (sign : CuffVector g n)
    (hSign : ∀ i, sign i = 1 ∨ sign i = -1)
    (hLength : ∀ rho i,
      physicalLength ((move rho).val.hom (D₁.axis i).deck) =
        physicalLength (rho.val.hom (D₀.axis (e i)).deck))
    (hTwist : ∀ rho tau i t, BorderedWP.PhysicalTwistRelation D₀ i rho tau t →
      BorderedWP.PhysicalTwistRelation D₁ (e.symm i) (move rho) (move tau) (sign (e.symm i) * t)) :
    MeasurePreserving T (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  apply bordered_markedFNMeasure_preserved_of_coordinateMeasure_preserving C₀ C₁ T
  let f := (C₀.chart.symm.trans T).trans C₁.chart
  change MeasurePreserving f (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n)
  refine positiveCoordinateMeasure_preserved_of_signed_common_cuffs f e sign hSign ?_ ?_
  · intro p
    obtain ⟨rho,hrho⟩ := Quot.exists_rep (C₀.chart.symm p)
    have hP : C₀.chart (BorderedWP.toMarkedClass rho) = p := by
      change Quot.mk _ rho = C₀.chart.symm p at hrho
      rw [BorderedWP.toMarkedClass,hrho,C₀.chart.apply_symm_apply]
    funext i
    change (C₁.chart (T (C₀.chart.symm p))).val.1 i = p.val.1 (e i)
    rw [←hP,C₀.chart.symm_apply_apply,hMove,C₁.actualLength,C₀.actualLength]
    exact hLength rho i
  · intro p i t
    obtain ⟨rho,hrho⟩ := Quot.exists_rep (C₀.chart.symm p)
    have hP : C₀.chart (BorderedWP.toMarkedClass rho) = p := by
      change Quot.mk _ rho = C₀.chart.symm p at hrho
      rw [BorderedWP.toMarkedClass,hrho,C₀.chart.apply_symm_apply]
    obtain ⟨tau,hTau,_⟩ := C₀.physicalTwists rho i t
    have h₀ : C₀.chart (BorderedWP.toMarkedClass tau) = borderedFNTwistCoordinate i p t := by
      apply Subtype.ext
      rw [C₀.actualTwist rho tau _ _ hTau,hP]
      rfl
    have h₁ : C₁.chart (BorderedWP.toMarkedClass (move tau)) =
        borderedFNTwistCoordinate (e.symm i) (C₁.chart (BorderedWP.toMarkedClass (move rho)))
          (sign (e.symm i) * t) :=
      Subtype.ext (C₁.actualTwist _ _ _ _ (hTwist rho tau i t hTau))
    change C₁.chart (T (C₀.chart.symm (borderedFNTwistCoordinate i p t))) =
      borderedFNTwistCoordinate (e.symm i) (C₁.chart (T (C₀.chart.symm p))) (sign (e.symm i) * t)
    rw [←h₀,←hP,C₀.chart.symm_apply_apply,C₀.chart.symm_apply_apply,hMove,hMove]
    exact h₁

end WP.V5.BoundaryRelabelProposal
