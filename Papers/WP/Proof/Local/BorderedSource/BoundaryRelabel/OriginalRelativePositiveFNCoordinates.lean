import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FNCuffCoordinates
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BorderedRelabelCoordinateFibre

/-! Split the original positive chart into the selected waist and its
common lengths and twists, retaining exactly the positivity constraints. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open WP.V5.Local.FN WP.V5.Local.Statements

namespace WP.V5.BoundaryRelabelProposal

variable {g n : ℕ}

abbrev RelativePositiveLengths (i : Fin (pantsDimension g n)) :=
  {p : OtherCuffVector i // ∀ j, 0 < p j} × {v : ℝ // 0 < v}

abbrev RelativePositiveFNCoordinates (i : Fin (pantsDimension g n)) :=
  (RelativePositiveLengths i × ℝ) × OtherCuffVector i

private def relativePositiveFNCuffTuple (i : Fin (pantsDimension g n))
    (p : RelativePositiveFNCoordinates i) : FNCuffCoordinates i :=
  (((p.1.1.1.val,p.1.1.2.val),p.1.2),p.2)

private theorem relativePositiveFNCuffTuple_measurable (i : Fin (pantsDimension g n)) :
    Measurable (relativePositiveFNCuffTuple i) :=
  ((((measurable_subtype_coe.comp measurable_fst.fst.fst).prodMk
    (measurable_subtype_coe.comp measurable_fst.fst.snd)).prodMk measurable_fst.snd).prodMk
    measurable_snd)

private def toRelativePositiveFN (i : Fin (pantsDimension g n))
    (p : PositiveFNDomain g n) : RelativePositiveFNCoordinates i :=
  ((⟨⟨fun j => p.val.1 j.val,fun j => p.property j.val⟩,
    ⟨p.val.1 i,p.property i⟩⟩,p.val.2 i),fun j => p.val.2 j.val)

private def fromRelativePositiveFN (i : Fin (pantsDimension g n))
    (p : RelativePositiveFNCoordinates i) : PositiveFNDomain g n :=
  ⟨(fnCuffCoordinates i).symm (relativePositiveFNCuffTuple i p),by
    rw [fnPositiveCone_eq_preimage_fnCuffPositiveSet,mem_preimage,
      MeasurableEquiv.apply_symm_apply]
    exact ⟨p.1.1.1.property,p.1.1.2.property⟩⟩

/-- The selected waist length and the common positive lengths are the
base of both the old and the changed relative chart. -/
def relativePositiveFNCoordinates (i : Fin (pantsDimension g n)) :
    PositiveFNDomain g n ≃ᵐ RelativePositiveFNCoordinates i where
  toFun := toRelativePositiveFN i
  invFun := fromRelativePositiveFN i
  left_inv p := by
    apply Subtype.ext
    change (fnCuffCoordinates i).symm (fnCuffCoordinates i p.val) = p.val
    exact (fnCuffCoordinates i).symm_apply_apply _
  right_inv p := by
    have h : fnCuffCoordinates i ((fnCuffCoordinates i).symm (relativePositiveFNCuffTuple i p)) =
        relativePositiveFNCuffTuple i p := (fnCuffCoordinates i).apply_symm_apply _
    rw [fnCuffCoordinates_apply] at h
    apply Prod.ext
    · apply Prod.ext
      · exact Prod.ext (Subtype.ext (congrArg (fun q : FNCuffCoordinates i => q.1.1.1) h))
          (Subtype.ext (congrArg (fun q : FNCuffCoordinates i => q.1.1.2) h))
      · exact congrArg (fun q : FNCuffCoordinates i => q.1.2) h
    · exact congrArg (fun q : FNCuffCoordinates i => q.2) h
  measurable_toFun := by
    have hA : Measurable (fun p : PositiveFNDomain g n =>
        ⟨fun j => p.val.1 j.val, fun j => p.property j.val⟩ :
        PositiveFNDomain g n → {p : OtherCuffVector i // ∀ j, 0 < p j}) := by
      apply Measurable.subtype_mk
      apply Measurable.of_eval
      intro j
      exact (measurable_pi_apply j.val).comp (measurable_fst.comp measurable_subtype_coe)
    have hB : Measurable (fun p : PositiveFNDomain g n =>
        ⟨p.val.1 i,p.property i⟩ : PositiveFNDomain g n → {v : ℝ // 0 < v}) :=
      Measurable.subtype_mk ((measurable_pi_apply i).comp (measurable_fst.comp measurable_subtype_coe))
    have hC : Measurable (fun p : PositiveFNDomain g n => p.val.2 i) :=
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_subtype_coe)
    have hD : Measurable (fun (p : PositiveFNDomain g n) (j : {j // j ≠ i}) => p.val.2 j.val) :=
      Measurable.of_eval fun j => (measurable_pi_apply j.val).comp (measurable_snd.comp measurable_subtype_coe)
    exact ((hA.prodMk hB).prodMk hC).prodMk hD
  measurable_invFun := Measurable.subtype_mk
    ((fnCuffCoordinates i).symm.measurable.comp (relativePositiveFNCuffTuple_measurable i))

theorem relativePositiveFNCoordinates_lengths (i : Fin (pantsDimension g n))
    (p : PositiveFNDomain g n) :
    (relativePositiveFNCoordinates i p).1.1.1.val = (fun j : {j // j ≠ i} => p.val.1 j.val) ∧
      (relativePositiveFNCoordinates i p).1.1.2.val = p.val.1 i := ⟨rfl,rfl⟩

theorem relativePositiveFNCoordinates_twist (i : Fin (pantsDimension g n))
    (p : PositiveFNDomain g n) (t : ℝ) :
    relativePositiveFNCoordinates i (borderedFNTwistCoordinate i p t) =
      (((relativePositiveFNCoordinates i p).1.1,(relativePositiveFNCoordinates i p).1.2+t),
        (relativePositiveFNCoordinates i p).2) := by
  apply Prod.ext
  · refine Prod.ext ?_ ?_
    · rfl
    · simp [relativePositiveFNCoordinates,toRelativePositiveFN,borderedFNTwistCoordinate]
  · funext j
    simp [relativePositiveFNCoordinates,toRelativePositiveFN,borderedFNTwistCoordinate,j.property]

theorem relativePositiveFNCoordinates_spectator (i : Fin (pantsDimension g n))
    (j : {j // j ≠ i}) (p : PositiveFNDomain g n) (t : ℝ) :
    relativePositiveFNCoordinates i (borderedFNTwistCoordinate j.val p t) =
      ((relativePositiveFNCoordinates i p).1,
        Function.update (relativePositiveFNCoordinates i p).2 j ((relativePositiveFNCoordinates i p).2 j+t)) := by
  classical
  apply Prod.ext
  · refine Prod.ext ?_ ?_
    · rfl
    · simp [relativePositiveFNCoordinates,toRelativePositiveFN,borderedFNTwistCoordinate,Ne.symm j.property]
  · funext k
    by_cases h : k = j
    · subst k
      simp [relativePositiveFNCoordinates,toRelativePositiveFN,borderedFNTwistCoordinate]
    · have hv : k.val ≠ j.val := fun h' => h (Subtype.ext h')
      simp [relativePositiveFNCoordinates,toRelativePositiveFN,borderedFNTwistCoordinate,Function.update_of_ne h,hv]

#print axioms relativePositiveFNCoordinates
#print axioms relativePositiveFNCoordinates_lengths
#print axioms relativePositiveFNCoordinates_twist
#print axioms relativePositiveFNCoordinates_spectator

end WP.V5.BoundaryRelabelProposal
