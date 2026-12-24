import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalOneCuffMarkedMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BorderedCommonCuffTransport

/-! The original ambient one-cuff transition keeps the common physical
twists as full Lebesgue factors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements
open WP.V5.Local.Representation WP.V5.Local.Joint

private theorem hasDerivAt_translate_origin {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) :
    HasDerivAt (fun t : ℝ => f (x+t)) d 0 := by
  have ht : HasDerivAt (fun t : ℝ => x+t) 1 0 := (hasDerivAt_id 0).const_add x
  have h' : HasDerivAt f d (x+0) := by rwa [add_zero]
  have hComp : HasDerivAt (f ∘ (fun t : ℝ => x+t)) (d*1) 0 := h'.comp 0 ht
  rw [mul_one] at hComp
  exact hComp

/-- A measurable one-cuff coordinate change with reciprocal
physical derivatives preserves the complete positive-coordinate measure. -/
theorem coordinate_changed_cuff_measure_of_physical_reciprocity
    {g n : ℕ} (i : Fin (pantsDimension g n))
    (H : PositiveFNDomain g n ≃ᵐ PositiveFNDomain g n)
    (hLength : ∀ (p : PositiveFNDomain g n) (j : {j // j ≠ i}), (H p).val.1 j.val = p.val.1 j.val)
    (hTwists : ∀ (p : PositiveFNDomain g n) (j : {j // j ≠ i}) (t : ℝ),
        H (borderedFNTwistCoordinate j.val p t) = borderedFNTwistCoordinate j.val (H p) t)
    (hForward : ∀ p : PositiveFNDomain g n, ∃ d : ℝ → ℝ,
        (∀ t, HasDerivAt (fun s => (H (borderedFNTwistCoordinate i p s)).val.1 i) (d t) t) ∧
        Continuous d ∧ {t | d t = 0}.Subsingleton)
    (hBackward : ∀ q : PositiveFNDomain g n, ∃ d : ℝ → ℝ,
        (∀ t, HasDerivAt (fun s => (H.symm (borderedFNTwistCoordinate i q s)).val.1 i) (d t) t) ∧
        Continuous d ∧ {t | d t = 0}.Subsingleton)
    (hReciprocal : ∀ p : PositiveFNDomain g n, ∃ a b : ℝ,
        HasDerivAt (fun t => (H (borderedFNTwistCoordinate i p t)).val.1 i) a 0 ∧
        HasDerivAt (fun t => (H.symm (borderedFNTwistCoordinate i (H p) t)).val.1 i) b 0 ∧
        |a| = |b|) :
    MeasurePreserving H (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n) := by
  classical
  let Y := OtherCuffVector i
  let A := fnCuffCoordinates i
  let U := (A.symm.trans (measurableCoordinateExtension H)).trans A
  have hChart (p : PositiveFNDomain g n) : U (A p.val) = A (H p).val := by
    change A (measurableCoordinateExtension H (A.symm (A p.val))) = _
    rw [A.symm_apply_apply,measurableCoordinateExtension_apply,coordinateMapExtend,dite_eq_left p.property]
  have hOneTwist (x : FNCuffBase i) (s : Y) (j : {j // j ≠ i}) (t : ℝ) :
      U (x,s+Pi.single j t) = ((U (x,s)).1,(U (x,s)).2+Pi.single j t) := by
    simpa only [U,A,MeasurableEquiv.trans_apply,measurableCoordinateExtension_apply,
      Function.comp_apply] using fnCuffCoordinates_extends_common_twist_map i H hTwists x s j t
  have hCov (x : FNCuffBase i) (s t : Y) : U (x,s+t) = ((U (x,s)).1,(U (x,s)).2+t) := by
    let v (I : Finset {j // j ≠ i}) : Y := ∑ j ∈ I, Pi.single j (t j)
    have hPartial (I : Finset {j // j ≠ i}) :
        U (x,s+v I) = ((U (x,s)).1,(U (x,s)).2+v I) := by
      induction I using Finset.induction_on with
      | empty => simp [v]
      | @insert j I hj ih =>
        have he : v (insert j I) = v I + Pi.single j (t j) := by
          change (∑ k ∈ insert j I, Pi.single k (t k) : {j // j ≠ i} → ℝ) = _
          rw [Finset.sum_insert hj]
          exact add_comm _ _
        rw [he,←add_assoc,hOneTwist,ih]
        exact Prod.ext rfl (add_assoc _ _ _)
    have hUniv : v Finset.univ = t := by
      funext j
      change (∑ k ∈ Finset.univ, Pi.single k (t k) : {j // j ≠ i} → ℝ) j = t j
      simp [Finset.sum_apply,Pi.single_apply]
    exact hUniv ▸ hPartial Finset.univ
  let B := commonTwistBaseEquiv U hCov
  have hBase (p : PositiveFNDomain g n) : B (A p.val).1 = (A (H p).val).1 := by
    change (U ((A p.val).1,0)).1 = _
    have h := congrArg Prod.fst (hCov (A p.val).1 0 (A p.val).2)
    simpa only [zero_add,Prod.mk.eta, hChart] using h.symm
  have hBack (p : PositiveFNDomain g n) : B.symm (A p.val).1 = (A (H.symm p).val).1 := by
    apply B.injective
    rw [B.apply_symm_apply,hBase,H.apply_symm_apply]
  have hTw (p : PositiveFNDomain g n) (t : ℝ) :
      (A (borderedFNTwistCoordinate i p t).val).1 =
        ((A p.val).1.1,(A p.val).1.2+t) := by
    change (fnCuffCoordinates i (borderedFNTwistCoordinate i p t).val).1 =
      ((fnCuffCoordinates i p.val).1.1,(fnCuffCoordinates i p.val).1.2+t)
    rw [fnCuffCoordinates_apply,fnCuffCoordinates_apply]
    change (_,p.val.2 i+if i=i then t else 0) = _
    rw [ite_eq_left rfl]
    rfl
  have hRead (p : PositiveFNDomain g n) :
      ((A p.val).1.1.2) = p.val.1 i := rfl
  have hForwardRead (p : PositiveFNDomain g n) (t : ℝ) :
      (H (borderedFNTwistCoordinate i p t)).val.1 i =
        (B ((A p.val).1.1,(A p.val).1.2+t)).1.2 := by
    rw [←hTw, hBase,hRead]
  have hBackwardRead (p : PositiveFNDomain g n) (t : ℝ) :
      (H.symm (borderedFNTwistCoordinate i p t)).val.1 i =
        (B.symm ((A p.val).1.1,(A p.val).1.2+t)).1.2 := by
    rw [←hTw, hBack,hRead]
  let pAt (x : FNCuffBase i) (hx : x ∈ fnCuffPositiveBase i) : PositiveFNDomain g n :=
    ⟨A.symm (x,0),by
      rw [fnPositiveCone_eq_preimage_fnCuffPositiveSet,mem_preimage]
      change A (A.symm (x,0)) ∈ _
      rw [A.apply_symm_apply]
      exact hx⟩
  have hAt (x : FNCuffBase i) (hx : x ∈ fnCuffPositiveBase i) :
      A (pAt x hx).val = (x,0) := A.apply_symm_apply _
  let d₀ (x : Y × ℝ) (t : ℝ) := deriv (fun s => (B (x,s)).1.2) t
  let d₁ (x : Y × ℝ) (t : ℝ) := deriv (fun s => (B.symm (x,s)).1.2) t
  have hReg₀ (x : Y × ℝ) (hx : (x,0) ∈ fnCuffPositiveBase i) :
      (∀ t, HasDerivAt (fun s => (B (x,s)).1.2) (d₀ x t) t) ∧
      Continuous (d₀ x) ∧ {t | d₀ x t = 0}.Subsingleton := by
    let p := pAt (x,0) hx
    obtain ⟨d,hd,hCont,hCrit⟩ := hForward p
    have hFun : (fun s => (H (borderedFNTwistCoordinate i p s)).val.1 i) =
        (fun s => (B (x,s)).1.2) := by
      funext s
      rw [hForwardRead,hAt (x,0) hx,zero_add]
    rw [hFun] at hd
    have he : d₀ x = d := funext fun t => (hd t).deriv
    rw [he]
    exact ⟨hd,hCont,hCrit⟩
  have hReg₁ (x : Y × ℝ) (hx : (x,0) ∈ fnCuffPositiveBase i) :
      (∀ t, HasDerivAt (fun s => (B.symm (x,s)).1.2) (d₁ x t) t) ∧
      Continuous (d₁ x) ∧ {t | d₁ x t = 0}.Subsingleton := by
    let p := pAt (x,0) hx
    obtain ⟨d,hd,hCont,hCrit⟩ := hBackward p
    have hFun : (fun s => (H.symm (borderedFNTwistCoordinate i p s)).val.1 i) =
        (fun s => (B.symm (x,s)).1.2) := by
      funext s
      rw [hBackwardRead,hAt (x,0) hx,zero_add]
    rw [hFun] at hd
    have he : d₁ x = d := funext fun t => (hd t).deriv
    rw [he]
    exact ⟨hd,hCont,hCrit⟩
  have hLengthBase (x : FNCuffBase i) (hx : x ∈ fnCuffPositiveBase i) :
      (B x).1.1 = x.1.1 := by
    let p := pAt x hx
    have h := hBase p
    rw [hAt x hx] at h
    change B x = (A (H p).val).1 at h
    rw [h]
    have hp : (A p.val).1.1.1 = x.1.1 := by rw [hAt x hx]
    rw [←hp]
    exact funext (hLength p)
  refine coordinate_measure_of_reciprocal_fibres i H U hChart hCov
    hLengthBase d₀ d₁ hReg₀ hReg₁ ?_
  change ∀ x : FNCuffBase i, x ∈ fnCuffPositiveBase i → |d₀ x.1 x.2| = |d₁ (B x).1 (B x).2|
  intro x hx
  let p := pAt x hx
  have hBp : B x ∈ fnCuffPositiveBase i := by
    have hF : A (H p).val ∈ fnCuffPositiveSet i := by
      exact (Set.ext_iff.mp (fnPositiveCone_eq_preimage_fnCuffPositiveSet i) (H p).val).mp
        (H p).property
    have h := hBase p
    rw [hAt x hx] at h
    exact h.symm ▸ hF
  obtain ⟨a,b,ha,hb,hR⟩ := hReciprocal p
  have ha' : HasDerivAt (fun t => (B (x.1,x.2+t)).1.2) a 0 := by
    have h : (fun t => (H (borderedFNTwistCoordinate i p t)).val.1 i) =
      (fun t => (B (x.1,x.2+t)).1.2) := by
        funext t
        rw [hForwardRead,hAt x hx]
    rwa [h] at ha
  have hb' : HasDerivAt (fun t => (B.symm ((B x).1,(B x).2+t)).1.2) b 0 := by
    have hp : (A (H p).val).1 = B x := by rw [←hBase,hAt x hx]
    have h : (fun t => (H.symm (borderedFNTwistCoordinate i (H p) t)).val.1 i) =
      (fun t => (B.symm ((B x).1,(B x).2+t)).1.2) := by
        funext t
        rw [hBackwardRead,hp]
    rwa [h] at hb
  have he₀ := (hasDerivAt_translate_origin ((hReg₀ x.1 hx).1 x.2)).deriv.symm.trans ha'.deriv
  have he₁ := (hasDerivAt_translate_origin ((hReg₁ (B x).1 hBp).1 (B x).2)).deriv.symm.trans hb'.deriv
  exact (congrArg abs he₀).trans (hR.trans (congrArg abs he₁).symm)

/-- A genuine ambient cuff replacement preserves the original marked measure
when the two crossed-length fibres have reciprocal derivative magnitudes,
and the unchanged cuffs retain their lengths and physical twists. -/
theorem original_ambient_changed_cuff_marked_measure_of_physical_reciprocity
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D E : ReferencePants R P g} {L M : Fin n → ℝ}
    (C₀ : BorderedWP.ClassicalFNCoordinates D L) (C₁ : BorderedWP.ClassicalFNCoordinates E M)
    (T : BorderedWP.MarkedClass P L ≃ₜ BorderedWP.MarkedClass P M)
    (i : Fin (pantsDimension g n))
    (hLength : let H := (C₀.chart.symm.trans T).trans C₁.chart
      ∀ (p : PositiveFNDomain g n) (j : {j // j ≠ i}), (H p).val.1 j.val = p.val.1 j.val)
    (hTwists : let H := (C₀.chart.symm.trans T).trans C₁.chart
      ∀ (p : PositiveFNDomain g n) (j : {j // j ≠ i}) (t : ℝ),
        H (borderedFNTwistCoordinate j.val p t) = borderedFNTwistCoordinate j.val (H p) t)
    (hForward : let H := (C₀.chart.symm.trans T).trans C₁.chart
      ∀ p : PositiveFNDomain g n, ∃ d : ℝ → ℝ,
        (∀ t, HasDerivAt (fun s => (H (borderedFNTwistCoordinate i p s)).val.1 i) (d t) t) ∧
        Continuous d ∧ {t | d t = 0}.Subsingleton)
    (hBackward : let H := (C₀.chart.symm.trans T).trans C₁.chart
      ∀ q : PositiveFNDomain g n, ∃ d : ℝ → ℝ,
        (∀ t, HasDerivAt (fun s => (H.symm (borderedFNTwistCoordinate i q s)).val.1 i) (d t) t) ∧
        Continuous d ∧ {t | d t = 0}.Subsingleton)
    (hReciprocal : let H := (C₀.chart.symm.trans T).trans C₁.chart
      ∀ p : PositiveFNDomain g n, ∃ a b : ℝ,
        HasDerivAt (fun t => (H (borderedFNTwistCoordinate i p t)).val.1 i) a 0 ∧
        HasDerivAt (fun t => (H.symm (borderedFNTwistCoordinate i (H p) t)).val.1 i) b 0 ∧
        |a| = |b|) :
    MeasurePreserving T (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  apply bordered_markedFNMeasure_preserved_of_coordinateMeasure_preserving C₀ C₁ T
  exact coordinate_changed_cuff_measure_of_physical_reciprocity i
    ((C₀.chart.symm.trans T).trans C₁.chart).toMeasurableEquiv hLength hTwists
    hForward hBackward hReciprocal

#print axioms coordinate_changed_cuff_measure_of_physical_reciprocity
#print axioms original_ambient_changed_cuff_marked_measure_of_physical_reciprocity

/-- The genuine one-cuff charts preserve the original marked measure
when both literal crossed-length fibres are regular with reciprocal
derivative magnitudes. No common-twist assumption is needed in rank one. -/
theorem original_single_cuff_marked_measure_of_physical_reciprocity
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D E : ReferencePants R P g} {L M : Fin n → ℝ}
    (C₀ : BorderedWP.ClassicalFNCoordinates D L) (C₁ : BorderedWP.ClassicalFNCoordinates E M)
    (T : BorderedWP.MarkedClass P L ≃ₜ BorderedWP.MarkedClass P M)
    (i : Fin (pantsDimension g n)) (hOne : Subsingleton (Fin (pantsDimension g n)))
    (hForward : let H := (C₀.chart.symm.trans T).trans C₁.chart
      ∀ p : PositiveFNDomain g n, ∃ d : ℝ → ℝ,
        (∀ t, HasDerivAt (fun s => (H (borderedFNTwistCoordinate i p s)).val.1 i) (d t) t) ∧
        Continuous d ∧ {t | d t = 0}.Subsingleton)
    (hBackward : let H := (C₀.chart.symm.trans T).trans C₁.chart
      ∀ q : PositiveFNDomain g n, ∃ d : ℝ → ℝ,
        (∀ t, HasDerivAt (fun s => (H.symm (borderedFNTwistCoordinate i q s)).val.1 i) (d t) t) ∧
        Continuous d ∧ {t | d t = 0}.Subsingleton)
    (hReciprocal : let H := (C₀.chart.symm.trans T).trans C₁.chart
      ∀ p : PositiveFNDomain g n, ∃ a b : ℝ,
        HasDerivAt (fun t => (H (borderedFNTwistCoordinate i p t)).val.1 i) a 0 ∧
        HasDerivAt (fun t => (H.symm (borderedFNTwistCoordinate i (H p) t)).val.1 i) b 0 ∧
        |a| = |b|) :
    MeasurePreserving T (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  refine original_ambient_changed_cuff_marked_measure_of_physical_reciprocity
    C₀ C₁ T i ?_ ?_ hForward hBackward hReciprocal
  · dsimp only
    intro _ j
    exact (j.property (hOne.elim j.val i)).elim
  · dsimp only
    intro _ j _
    exact (j.property (hOne.elim j.val i)).elim

#print axioms original_single_cuff_marked_measure_of_physical_reciprocity

end WP.V5.BoundaryRelabelProposal
