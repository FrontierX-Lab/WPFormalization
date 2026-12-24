import Papers.WP.Proof.AlgebraicGeometry.ActualTwoRationalPointsPinchTruncations
import Papers.WP.Proof.AlgebraicGeometry.ActualAdicLocalizationCompletion

/-! The conductor-adic completion of the genuine two-point pinching algebra
is the equal-residue subring of the product of the two completed branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion

namespace WP.AlgebraicGeometry

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (f g : B →ₐ[K] K)

private abbrev R := f.equalizer g
private abbrev J (u : B →ₐ[K] K) := RingHom.ker u.toRingHom
private abbrev I := J f ⊓ J g
private abbrev m := (I f g).comap (algebraMap (R f g) B)
private abbrev C := AdicCompletion (m f g) (R f g)
private abbrev D (u : B →ₐ[K] K) := AdicCompletion (J u) B

/-- Reduction of the actual completed branch to its given rational residue field. -/
def actualPinchCompletedBranchResidue (u : B →ₐ[K] K) : D u →+* K :=
  (actualPinchBranchResidue u 0).comp (evalₐ (J u) 1).toRingHom

private abbrev dl := (actualPinchCompletedBranchResidue f).comp (RingHom.fst (D f) (D g))
private abbrev dr := (actualPinchCompletedBranchResidue g).comp (RingHom.snd (D f) (D g))
private abbrev P := (dl f g).eqLocus (dr f g)

private theorem map_le_left : (m f g).map (algebraMap (R f g) B) ≤ J f :=
  Ideal.map_le_iff_le_comap.mpr (Ideal.comap_mono inf_le_left)

private theorem map_le_right : (m f g).map (algebraMap (R f g) B) ≤ J g :=
  Ideal.map_le_iff_le_comap.mpr (Ideal.comap_mono inf_le_right)

private abbrev left : C f g →+* D f :=
  adicCompletionMap_of_map_le (algebraMap (R f g) B) (m f g) (J f) (map_le_left f g)

private abbrev right : C f g →+* D g :=
  adicCompletionMap_of_map_le (algebraMap (R f g) B) (m f g) (J g) (map_le_right f g)

private theorem compare (h : f ≠ g) (n : ℕ) (x : C f g) :
    (evalₐ (J f) (n + 1) (left f g x), evalₐ (J g) (n + 1) (right f g x)) =
      (actualTwoRationalPointsPinchTruncationIso f g h n (evalₐ (m f g) (n + 1) x)).val := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ (m f g) (n + 1) x)
  rw [adicCompletionMap_of_map_le_eval, adicCompletionMap_of_map_le_eval, ← ha,
    Ideal.quotientMap_mk, Ideal.quotientMap_mk, actualTwoRationalPointsPinchTruncationIso_mk]
  rfl

private def compareRingHom (h : f ≠ g) : C f g →+* P f g :=
  ((left f g).prod (right f g)).codRestrict (P f g) (fun x ↦ by
    change actualPinchBranchResidue f 0 (evalₐ (J f) 1 (left f g x)) =
      actualPinchBranchResidue g 0 (evalₐ (J g) 1 (right f g x))
    let pair := actualTwoRationalPointsPinchTruncationIso f g h 0 (evalₐ (m f g) 1 x)
    have he : actualPinchBranchResidue f 0 pair.val.1 =
        actualPinchBranchResidue g 0 pair.val.2 := pair.property
    have hPair : (evalₐ (J f) 1 (left f g x), evalₐ (J g) 1 (right f g x)) = pair.val :=
      compare f g h 0 x
    rw [show evalₐ (J f) 1 (left f g x) = pair.val.1 from congrArg Prod.fst hPair,
      show evalₐ (J g) 1 (right f g x) = pair.val.2 from congrArg Prod.snd hPair]
    exact he)

private theorem eval_residue (u : B →ₐ[K] K) (n : ℕ) (a : D u) :
    actualPinchBranchResidue u n (evalₐ (J u) (n + 1) a) =
      actualPinchCompletedBranchResidue u a := by
  change _ = actualPinchBranchResidue u 0 (evalₐ (J u) 1 a)
  rw [← actualAdicCompletion_eval_factorPow (J u) (Nat.succ_le_succ (Nat.zero_le n)) a]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (evalₐ (J u) (n + 1) a)
  rw [← hb, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  rfl

private abbrev lq (n : ℕ) :=
  (actualPinchBranchResidue f n).comp (RingHom.fst (B ⧸ J f ^ (n + 1)) (B ⧸ J g ^ (n + 1)))
private abbrev rq (n : ℕ) :=
  (actualPinchBranchResidue g n).comp (RingHom.snd (B ⧸ J f ^ (n + 1)) (B ⧸ J g ^ (n + 1)))

private def reducePair (n : ℕ) : P f g →+* (lq f g n).eqLocus (rq f g n) :=
  (((evalₐ (J f) (n + 1)).toRingHom.prodMap (evalₐ (J g) (n + 1)).toRingHom).comp
    (P f g).subtype).codRestrict ((lq f g n).eqLocus (rq f g n)) (fun a ↦ by
    change actualPinchBranchResidue f n (evalₐ (J f) (n + 1) a.val.1) =
      actualPinchBranchResidue g n (evalₐ (J g) (n + 1) a.val.2)
    rw [eval_residue, eval_residue]
    exact a.property)

private theorem zeroLevel_subsingleton {S : Type} [CommRing S] (I : Ideal S) :
    Subsingleton (S ⧸ I ^ 0) :=
  Ideal.Quotient.subsingleton_iff.mpr (by simp)

private def recoverLevel (h : f ≠ g) (n : ℕ) : P f g →+* R f g ⧸ (m f g) ^ n :=
  match n with
  | 0 => by
    let _ := zeroLevel_subsingleton (m f g)
    exact {
      toFun := fun _ ↦ 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ => Subsingleton.elim _ _ }
  | n + 1 =>
    (actualTwoRationalPointsPinchTruncationIso f g h n).symm.toRingHom.comp (reducePair f g n)

private theorem recovery_compatible (h : f ≠ g) {i j : ℕ} (hij : i ≤ j) :
    (Ideal.Quotient.factorPow (m f g) hij).comp (recoverLevel f g h j) = recoverLevel f g h i := by
  ext a : 1
  cases i with
  | zero => exact (zeroLevel_subsingleton (m f g)).elim _ _
  | succ i =>
    cases j with
    | zero => exact (Nat.not_succ_le_zero i hij).elim
    | succ j =>
      apply (actualTwoRationalPointsPinchTruncationIso f g h i).injective
      apply Subtype.ext
      change
        (actualTwoRationalPointsPinchTruncationIso f g h i (Ideal.Quotient.factorPow (m f g)
          hij ((actualTwoRationalPointsPinchTruncationIso f g h j).symm
            (reducePair f g j a)))).val =
        (actualTwoRationalPointsPinchTruncationIso f g h i
          ((actualTwoRationalPointsPinchTruncationIso f g h i).symm (reducePair f g i a))).val
      rw [RingEquiv.apply_symm_apply,
        actualTwoRationalPointsPinchTruncationIso_factor f g h (Nat.le_of_succ_le_succ hij),
        RingEquiv.apply_symm_apply]
      change
        (Ideal.Quotient.factorPow (J f) hij (evalₐ (J f) (j + 1) a.val.1),
          Ideal.Quotient.factorPow (J g) hij (evalₐ (J g) (j + 1) a.val.2)) =
        (evalₐ (J f) (i + 1) a.val.1, evalₐ (J g) (i + 1) a.val.2)
      rw [actualAdicCompletion_eval_factorPow, actualAdicCompletion_eval_factorPow]

private def recover (h : f ≠ g) : P f g →+* C f g :=
  liftRingHom (m f g) (recoverLevel f g h) (recovery_compatible f g h)

set_option maxHeartbeats 3100000 in
-- Read the two genuine branch reductions at each conductor power.
private theorem recover_left (h : f ≠ g) (x : C f g) :
    recover f g h (compareRingHom f g h x) = x := by
  apply ext_evalₐ
  intro n
  cases n with
  | zero => exact (zeroLevel_subsingleton (m f g)).elim _ _
  | succ n =>
    rw [recover, evalₐ_liftRingHom]
    apply (actualTwoRationalPointsPinchTruncationIso f g h n).injective
    apply Subtype.ext
    change
      (actualTwoRationalPointsPinchTruncationIso f g h n
        ((actualTwoRationalPointsPinchTruncationIso f g h n).symm
          (reducePair f g n (compareRingHom f g h x)))).val = _
    rw [RingEquiv.apply_symm_apply]
    exact compare f g h n x

set_option maxHeartbeats 3400000 in
-- Test equality of completed branch pairs at their original finite quotients.
private theorem recover_right (h : f ≠ g) (a : P f g) :
    compareRingHom f g h (recover f g h a) = a := by
  apply Subtype.ext
  have H (n : ℕ) :
      (evalₐ (J f) (n + 1) (left f g (recover f g h a)),
        evalₐ (J g) (n + 1) (right f g (recover f g h a))) = (reducePair f g n a).val := by
    rw [compare f g h n, recover, evalₐ_liftRingHom]
    change
      (actualTwoRationalPointsPinchTruncationIso f g h n
        ((actualTwoRationalPointsPinchTruncationIso f g h n).symm (reducePair f g n a))).val = _
    rw [RingEquiv.apply_symm_apply]
  apply Prod.ext
  · apply ext_evalₐ
    intro n
    cases n with
    | zero => exact (zeroLevel_subsingleton (J f)).elim _ _
    | succ n => exact congrArg Prod.fst (H n)
  · apply ext_evalₐ
    intro n
    cases n with
    | zero => exact (zeroLevel_subsingleton (J g)).elim _ _
    | succ n => exact congrArg Prod.snd (H n)

/-- Completion at the actual conductor identifies the pinching algebra with the
subring of pairs of completed original branches having the same residue. -/
def actualTwoRationalPointsPinchCompletionIso (h : f ≠ g) : C f g ≃+* P f g :=
  { compareRingHom f g h with
    invFun := recover f g h
    left_inv := recover_left f g h
    right_inv := recover_right f g h }

end WP.AlgebraicGeometry
