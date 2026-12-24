import Papers.WP.Proof.AlgebraicGeometry.RelativeAdicCompletionMap
import Papers.WP.Proof.AlgebraicGeometry.RelativeCompletionBaseChangeLevel

/-! Compatibility of the actual target-stalk completion with tensoring by the completed base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion IsLocalRing
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R B : Type*} [CommRing R] [CommRing B] [IsLocalRing R] [IsLocalRing B]
  [Algebra R B] [IsLocalHom (algebraMap R B)]

local notation "Rc" => AdicCompletion (maximalIdeal R) R
local notation "Bc" => AdicCompletion (maximalIdeal B) B
local notation "C" => Rc ⊗[R] B
local notation "iB" => AlgHom.toRingHom (Algebra.TensorProduct.includeRight (R := R) (A := Rc) (B := B))
local notation "IC" => Ideal.map iB (maximalIdeal B)
local notation "Cc" => AdicCompletion IC C

/-- The map of actual completions induced by the inclusion into the tensor base change. -/
def relativeCompletionBaseChangeMap : Bc →+* Cc :=
  adicCompletionMap_of_map_le iB (maximalIdeal B) IC le_rfl

variable [IsNoetherianRing R] [IsNoetherianRing B]

private def baseChangeLevel (n : ℕ) : (C ⧸ IC ^ n) ≃ₐ[R] B ⧸ maximalIdeal B ^ n :=
  (Ideal.quotientEquivAlgOfEq R (Ideal.map_pow iB (maximalIdeal B) n).symm).trans
    (completeBaseChangeLevelEquiv (R := R) (B := B) n)

omit [IsNoetherianRing B] in
private theorem baseChangeLevel_symm_mk (n : ℕ) (b : B) :
    (baseChangeLevel (R := R) (B := B) n).symm (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (iB b) := by
  change (Ideal.quotientEquivAlgOfEq R (Ideal.map_pow iB (maximalIdeal B) n).symm).symm
    ((completeBaseChangeLevelEquiv (R := R) (B := B) n).symm (Ideal.Quotient.mk _ b)) = _
  rw [completeBaseChangeLevelEquiv_symm_mk]
  rfl

omit [IsNoetherianRing B] in
private theorem relativeCompletionBaseChangeMap_eval (n : ℕ) (x : Bc) :
    AdicCompletion.evalₐ IC n (relativeCompletionBaseChangeMap (R := R) (B := B) x) =
      (baseChangeLevel (R := R) (B := B) n).symm (AdicCompletion.evalₐ (maximalIdeal B) n x) := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal B) n x)
  rw [relativeCompletionBaseChangeMap, adicCompletionMap_of_map_le_eval, ← hb,
    Ideal.quotientMap_mk, baseChangeLevel_symm_mk]

/-- Completing the target first or completing the actual tensor base change along the target maximal ideal gives isomorphic rings. -/
theorem relativeCompletionBaseChangeMap_bijective :
    Function.Bijective (relativeCompletionBaseChangeMap (R := R) (B := B)) := by
  let Φ := relativeCompletionBaseChangeMap (R := R) (B := B)
  have hcomp : Φ.comp (algebraMap B Bc) = (algebraMap C Cc).comp iB :=
    adicCompletionMap_of_map_le_comp_algebraMap iB _ _ _
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply AdicCompletion.ext_evalₐ
    intro n
    apply (baseChangeLevel (R := R) (B := B) n).symm.injective
    rw [← relativeCompletionBaseChangeMap_eval, ← relativeCompletionBaseChangeMap_eval, hxy]
  · have hImage : (maximalIdeal Bc).map Φ = (IC).map (algebraMap C Cc) := by
      rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, hcomp, ← Ideal.map_map]
    have hFG : (IC).FG := (Ideal.fg_of_isNoetherianRing (maximalIdeal B)).map iB
    let : IsHausdorff ((maximalIdeal Bc).map Φ) Cc := hImage.symm ▸
      (AdicCompletion.isAdicComplete_self IC hFG).toIsHausdorff
    apply surjective_of_mk_map_comp_surjective (I := maximalIdeal Bc)
    rw [hImage]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ IC y)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
      ((baseChangeLevel (R := R) (B := B) 1) (Ideal.Quotient.mk _ c))
    have hcb : Ideal.Quotient.mk (IC ^ 1) c = Ideal.Quotient.mk _ (iB b) := by
      rw [← baseChangeLevel_symm_mk (R := R) (B := B), hb, AlgEquiv.symm_apply_apply]
    have hbc : iB b - c ∈ IC := by simpa only [pow_one] using Ideal.Quotient.eq.mp hcb.symm
    refine ⟨algebraMap B Bc b, Ideal.Quotient.eq.mpr ?_⟩
    rw [← AdicCompletion.ker_evalOneₐ_eq_map IC hFG]
    change AdicCompletion.evalOneₐ IC (Φ (algebraMap B Bc b) - y) = 0
    rw [show Φ (algebraMap B Bc b) = algebraMap C Cc (iB b) from RingHom.congr_fun hcomp b,
      map_sub, ← hc]
    change AdicCompletion.evalOneₐ IC (AdicCompletion.of IC C (iB b)) - Ideal.Quotient.mk IC c = 0
    simpa only [AdicCompletion.evalOneₐ_of, ← map_sub] using Ideal.Quotient.eq_zero_iff_mem.mpr hbc

omit [IsNoetherianRing B] in
/-- The comparison with the completed tensor base change respects the original map on completed base scalars. -/
theorem relativeCompletionBaseChangeMap_commutes (a : Rc) :
    relativeCompletionBaseChangeMap (R := R) (B := B)
      (adicCompletionMap_of_map_le (algebraMap R B) (maximalIdeal R) (maximalIdeal B)
        (map_maximalIdeal_le (algebraMap R B)) a) = algebraMap Rc Cc a := by
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n a)
  rw [relativeCompletionBaseChangeMap_eval, adicCompletionMap_of_map_le_eval, ← hr,
    Ideal.quotientMap_mk, baseChangeLevel_symm_mk, IsScalarTower.algebraMap_apply Rc C Cc,
    AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
  have hscalar : (algebraMap Rc C).comp (algebraMap R Rc) = (iB).comp (algebraMap R B) :=
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  have hpush : (maximalIdeal Rc ^ n).map (algebraMap Rc C) ≤ IC ^ n := by
    rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow, Ideal.map_map, hscalar, ← Ideal.map_map,
      ← Ideal.map_pow]
    apply Ideal.map_mono
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (map_maximalIdeal_le (algebraMap R B)) n
  have hdiff : algebraMap R Rc r - a ∈ maximalIdeal Rc ^ n := by
    rw [← localCompletion_eval_kernel R n]
    change AdicCompletion.evalₐ (maximalIdeal R) n (AdicCompletion.of (maximalIdeal R) R r - a) = 0
    rw [map_sub, AdicCompletion.evalₐ_of, hr, sub_self]
  apply Ideal.Quotient.eq.mpr
  rw [← show algebraMap Rc C (algebraMap R Rc r) = iB (algebraMap R B r) from RingHom.congr_fun hscalar r]
  change algebraMap Rc C (algebraMap R Rc r) - algebraMap Rc C a ∈ _
  rw [← map_sub]
  exact hpush (Ideal.mem_map_of_mem _ hdiff)

end WP.AlgebraicGeometry
