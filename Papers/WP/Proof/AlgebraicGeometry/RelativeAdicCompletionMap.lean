import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! The map on actual adic completions of a local ring map, with its original coefficient action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion IsLocalRing

namespace WP.AlgebraicGeometry

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem pow_le_comap_of_map_le (f : R →+* S) {I : Ideal R} {J : Ideal S}
    (h : I.map f ≤ J) (n : ℕ) : I ^ n ≤ (J ^ n).comap f := by
  apply Ideal.map_le_iff_le_comap.mp
  rw [Ideal.map_pow]
  exact Ideal.pow_right_mono h n

private theorem completionEval_compatible (I : Ideal R) {m n : ℕ} (h : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  induction x using AdicCompletion.induction_on with
  | h a =>
    simp only [AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
    apply Ideal.Quotient.eq.mpr
    exact sub_mem_comm_iff.mp (by
      simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using a.property h)

private def completionLevel (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J) (n : ℕ) :
    AdicCompletion I R →+* S ⧸ J ^ n :=
  (Ideal.quotientMap (J ^ n) f (pow_le_comap_of_map_le f h n)).comp (AdicCompletion.evalₐ I n).toRingHom

private theorem completionLevel_compatible (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J)
    {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow J hmn).comp (completionLevel f I J h n) = completionLevel f I J h m := by
  ext x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  have hm : AdicCompletion.evalₐ I m x = Ideal.Quotient.mk _ r := by
    rw [← completionEval_compatible I hmn x, ← hr, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  change Ideal.Quotient.factorPow J hmn
      (Ideal.quotientMap (J ^ n) f (pow_le_comap_of_map_le f h n) (AdicCompletion.evalₐ I n x)) =
    Ideal.quotientMap (J ^ m) f (pow_le_comap_of_map_le f h m) (AdicCompletion.evalₐ I m x)
  rw [← hr, hm, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]

/-- The original ring map induces a homomorphism of completions whenever it sends the source ideal into the target ideal. -/
def adicCompletionMap_of_map_le (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J) :
    AdicCompletion I R →+* AdicCompletion J S :=
  AdicCompletion.liftRingHom J (completionLevel f I J h) (completionLevel_compatible f I J h)

/-- Evaluation of the induced map is the reduction of the original ring map at the same power. -/
theorem adicCompletionMap_of_map_le_eval (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J)
    (n : ℕ) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ J n (adicCompletionMap_of_map_le f I J h x) =
      Ideal.quotientMap (J ^ n) f (pow_le_comap_of_map_le f h n) (AdicCompletion.evalₐ I n x) := by
  rw [adicCompletionMap_of_map_le,
    AdicCompletion.evalₐ_liftRingHom _ _ (completionLevel_compatible f I J h)]
  rfl

/-- The map of completions commutes with the original ring map on the actual coefficient images. -/
theorem adicCompletionMap_of_map_le_comp_algebraMap (f : R →+* S) (I : Ideal R) (J : Ideal S)
    (h : I.map f ≤ J) :
    (adicCompletionMap_of_map_le f I J h).comp (algebraMap R (AdicCompletion I R)) =
      (algebraMap S (AdicCompletion J S)).comp f := by
  ext r : 1
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [RingHom.comp_apply, RingHom.comp_apply, adicCompletionMap_of_map_le_eval]
  change Ideal.quotientMap (J ^ n) f (pow_le_comap_of_map_le f h n)
    (AdicCompletion.evalₐ I n (AdicCompletion.of I R r)) =
      AdicCompletion.evalₐ J n (AdicCompletion.of J S (f r))
  rw [AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]

variable [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]

/-- The maximal ideal of the completed source has image equal to the extension of the original maximal ideal to the completed target. -/
theorem localCompletionMap_maximalIdeal (f : R →+* S) [IsLocalHom f] :
    (maximalIdeal (AdicCompletion (maximalIdeal R) R)).map
      (adicCompletionMap_of_map_le f (maximalIdeal R) (maximalIdeal S) (map_maximalIdeal_le f)) =
      ((maximalIdeal R).map f).map (algebraMap S (AdicCompletion (maximalIdeal S) S)) := by
  rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map,
    adicCompletionMap_of_map_le_comp_algebraMap, ← Ideal.map_map]

/-- Locality of the original stalk map survives on its actual maximal-adic completions. -/
theorem localCompletionMap_isLocalHom [IsNoetherianRing S] (f : R →+* S) [IsLocalHom f] :
    IsLocalHom (adicCompletionMap_of_map_le f (maximalIdeal R) (maximalIdeal S) (map_maximalIdeal_le f)) := by
  apply ((IsLocalRing.local_hom_TFAE _).out 3 1).mp
  rw [localCompletionMap_maximalIdeal, AdicCompletion.maximalIdeal_eq_map (R := S)]
  exact Ideal.map_mono (map_maximalIdeal_le f)

end WP.AlgebraicGeometry
