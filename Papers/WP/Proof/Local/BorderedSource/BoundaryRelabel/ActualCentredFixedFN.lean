import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualBorelFNFromPhysicalAnchors

/-! A continuous physical center changes only the twist origin of the
same original fixed-length coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal

variable {g n : ℕ}

/-- Internal cuff lengths read from the actual positive coordinate pair. -/
def positiveFNInternalLengths (p : PositiveFNDomain g n) : PositiveInternalCuffLengths g n :=
  ⟨p.val.1, p.property⟩

theorem continuous_positiveFNInternalLengths :
    Continuous
      (positiveFNInternalLengths : PositiveFNDomain g n → PositiveInternalCuffLengths g n) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

/-- Coordinate point with the given internal lengths and zero physical
twist in the existing chart. -/
def originalZeroTwistCoordinates (x : PositiveInternalCuffLengths g n) : PositiveFNDomain g n :=
  ⟨(x.val, 0), x.property⟩

theorem continuous_originalZeroTwistCoordinates :
    Continuous
      (originalZeroTwistCoordinates : PositiveInternalCuffLengths g n → PositiveFNDomain g n) :=
  (continuous_subtype_val.prodMk continuous_const).subtype_mk _

private def changeContinuousTwistOrigin
    (o : PositiveInternalCuffLengths g n → Fin (pantsDimension g n) → ℝ) (ho : Continuous o) :
    PositiveFNDomain g n ≃ₜ PositiveFNDomain g n where
  toFun p := ⟨(p.val.1, p.val.2 - o (positiveFNInternalLengths p)), p.property⟩
  invFun p := ⟨(p.val.1, p.val.2 + o (positiveFNInternalLengths p)), p.property⟩
  left_inv _p := Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
  right_inv _p := Subtype.ext (Prod.ext rfl (add_sub_cancel_right _ _))
  continuous_toFun :=
    let hf := continuous_fst.comp (continuous_subtype_val : Continuous
      (Subtype.val : PositiveFNDomain g n → FNCoordinateSpace g n))
    let hs := continuous_snd.comp (continuous_subtype_val : Continuous
      (Subtype.val : PositiveFNDomain g n → FNCoordinateSpace g n))
    (hf.prodMk (hs.sub (ho.comp continuous_positiveFNInternalLengths))).subtype_mk _
  continuous_invFun :=
    let hf := continuous_fst.comp (continuous_subtype_val : Continuous
      (Subtype.val : PositiveFNDomain g n → FNCoordinateSpace g n))
    let hs := continuous_snd.comp (continuous_subtype_val : Continuous
      (Subtype.val : PositiveFNDomain g n → FNCoordinateSpace g n))
    (hf.prodMk (hs.add (ho.comp continuous_positiveFNInternalLengths))).subtype_mk _

/-- A single-component center with the actual signed coordinate covariance
is the same full-twist translate of its value at the old zero-twist point. -/
theorem original_twist_centre_full_coordinate_affine
    (q : PositiveFNDomain g n → ℝ) (j : Fin (pantsDimension g n))
    (hCov : ∀ p i t, q (borderedFNTwistCoordinate i p t) = q p - if j = i then t else 0) :
    ∀ p, q p = q (originalZeroTwistCoordinates (positiveFNInternalLengths p)) - p.val.2 j := by
  classical
  intro p
  let I := Fin (pantsDimension g n)
  let time : I → ℝ := p.val.2
  let step (r : PositiveFNDomain g n) (i : I) := borderedFNTwistCoordinate i r (time i)
  let addFor (k i : I) : ℝ := if k = i then time i else 0
  have hRead (is : List I) (x : PositiveFNDomain g n) :
      ((is.foldl step x).val.1 = x.val.1) ∧
      (∀ k : I, (is.foldl step x).val.2 k = x.val.2 k + (is.map (addFor k)).sum) ∧
      q (is.foldl step x) = q x - (is.map (addFor j)).sum := by
    induction is generalizing x with
    | nil =>
      exact ⟨rfl, fun _ => (add_zero _).symm, (sub_zero _).symm⟩
    | cons i is ih =>
      obtain ⟨hI, hT, hQ⟩ := ih (step x i)
      refine ⟨hI, ?_, ?_⟩
      · intro k
        change (is.foldl step (step x i)).val.2 k =
          x.val.2 k + (addFor k i + (is.map (addFor k)).sum)
        rw [hT]
        change (x.val.2 k + addFor k i) + (is.map (addFor k)).sum = _
        rw [add_assoc]
      · change q (is.foldl step (step x i)) =
          q x - (addFor j i + (is.map (addFor j)).sum)
        rw [hQ, hCov, sub_sub]
  let is := List.finRange (pantsDimension g n)
  let base := originalZeroTwistCoordinates (positiveFNInternalLengths p)
  have hs (k : I) : (is.map (addFor k)).sum = time k := by
    rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    simp [addFor]
  obtain ⟨hP, hT, hQ⟩ := hRead is base
  have hAll : is.foldl step base = p := by
    apply Subtype.ext
    refine Prod.ext hP ?_
    funext k
    rw [hT, hs]
    exact zero_add _
  rw [hAll, hs] at hQ
  exact hQ

end WP.V5.Local.BorderedSource

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.BorderedSource

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g} {L : Fin n → ℝ}

/-- Recalibrate an actual fixed physical chart without changing which
original deformations it parametrizes. -/
def ClassicalFNCoordinates.withContinuousTwistOrigin
    (C : ClassicalFNCoordinates D L)
    (o : PositiveInternalCuffLengths g n → Fin (pantsDimension g n) → ℝ) (ho : Continuous o) :
    ClassicalFNCoordinates D L where
  physicalTwists := C.physicalTwists
  chart := C.chart.trans (changeContinuousTwistOrigin o ho)
  actualLength ρ i := by
    change (C.chart (toMarkedClass ρ)).val.1 i = _
    exact C.actualLength ρ i
  actualTwist ρ σ i t h := by
    let r := C.chart (toMarkedClass ρ)
    let s := C.chart (toMarkedClass σ)
    have hTw := C.actualTwist ρ σ i t h
    have hLen : s.val.1 = r.val.1 := by
      have hL := congrArg (fun p : FNCoordinateSpace g n => p.1) hTw
      exact hL
    have hO : positiveFNInternalLengths s = positiveFNInternalLengths r := Subtype.ext hLen
    change (s.val.1, s.val.2 - o (positiveFNInternalLengths s)) =
      (r.val.1, fun j => (r.val.2 - o (positiveFNInternalLengths r)) j +
        (if j = i then t else 0))
    refine Prod.ext hLen ?_
    funext j
    have hT := congrArg (fun p : FNCoordinateSpace g n => p.2 j) hTw
    change s.val.2 j = r.val.2 j + (if j = i then t else 0) at hT
    change s.val.2 j - o (positiveFNInternalLengths s) j =
      r.val.2 j - o (positiveFNInternalLengths r) j + (if j = i then t else 0)
    rw [hT, hO]
    ring

theorem ClassicalFNCoordinates.withContinuousTwistOrigin_apply
    (C : ClassicalFNCoordinates D L)
    (o : PositiveInternalCuffLengths g n → Fin (pantsDimension g n) → ℝ) (ho : Continuous o)
    (x : MarkedClass P L) :
    ((C.withContinuousTwistOrigin o ho).chart x).val =
      ((C.chart x).val.1, (C.chart x).val.2 - o (positiveFNInternalLengths (C.chart x))) := rfl

end WP.V5.Local.BorderedWP
