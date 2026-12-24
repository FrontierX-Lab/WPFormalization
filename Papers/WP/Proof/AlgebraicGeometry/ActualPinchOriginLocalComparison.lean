import Papers.WP.Proof.AlgebraicGeometry.ActualTwoRationalPointsPinchOrigin
import Papers.WP.Proof.AlgebraicGeometry.ActualPinchCompletionBranchChange

/-! The actual local map of pinching algebras has the completed comparison
dictated by the original normalized branch maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion IsLocalRing

namespace WP.AlgebraicGeometry

variable {K B D : Type} [Field K] [CommRing B] [CommRing D] [Algebra K B] [Algebra K D]
  (F : B →ₐ[K] D) (f g : D →ₐ[K] K)

private abbrev R := (f.comp F).equalizer (g.comp F)
private abbrev S := f.equalizer g
private abbrev m := actualPinchOriginIdeal (f.comp F) (g.comp F)
private abbrev n := actualPinchOriginIdeal f g
private abbrev p := (actualTwoRationalPointsPinchMap F f g).toRingHom
private abbrev X := actualPinchOriginLocalRing (f.comp F) (g.comp F)
private abbrev Y := actualPinchOriginLocalRing f g

private theorem ideal_eq : m F f g = (n f g).comap (p F f g) := by
  ext r
  simp only [actualPinchOriginIdeal_eq_ker, Ideal.mem_comap, RingHom.mem_ker]; rfl

/-- The actual map between the local rings of the two genuine pinching models. -/
def actualPinchOriginLocalMap : X F f g →+* Y f g :=
  Localization.localRingHom (m F f g) (n f g) (p F f g) (ideal_eq F f g)

instance actualPinchOriginLocalMap_isLocal : IsLocalHom (actualPinchOriginLocalMap F f g) :=
  Localization.isLocalHom_localRingHom (m F f g) (n f g) (p F f g) (ideal_eq F f g)

private abbrev E := actualPinchOriginLocalizationCompletionIso (f.comp F) (g.comp F)
private abbrev E' := actualPinchOriginLocalizationCompletionIso f g

/-- The canonical maximal-adic completion of the original local pinching map. -/
def actualPinchOriginLocalCompletionMap :
    AdicCompletion (maximalIdeal (X F f g)) (X F f g) →+*
      AdicCompletion (maximalIdeal (Y f g)) (Y f g) :=
  adicCompletionMap_of_map_le (actualPinchOriginLocalMap F f g) (maximalIdeal (X F f g))
    (maximalIdeal (Y f g)) (map_maximalIdeal_le (actualPinchOriginLocalMap F f g))

set_option maxHeartbeats 2400000 in
-- Reduce both paths through their original localization maps on actual quotient representatives.
private theorem localCompletion_commutes (x : AdicCompletion (m F f g) (R F f g)) :
    actualPinchOriginLocalCompletionMap F f g (E F f g x) =
      E' f g (actualTwoRationalPointsPinchCompletionMap F f g x) := by
  apply AdicCompletion.ext_evalₐ
  intro k
  let l := actualPinchOriginLocalMap F f g
  let a := algebraMap (R F f g) (X F f g)
  let b := algebraMap (S f g) (Y f g)
  have hA : (m F f g).map a ≤ maximalIdeal (X F f g) :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal (m F f g) (X F f g)).le
  have hB : (n f g).map b ≤ maximalIdeal (Y f g) :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal (n f g) (Y f g)).le
  have hp : (m F f g).map (p F f g) ≤ n f g :=
    Ideal.map_le_iff_le_comap.mpr (ideal_eq F f g).le
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ (m F f g) k x)
  change evalₐ (maximalIdeal (Y f g)) k (adicCompletionMap_of_map_le l
    (maximalIdeal (X F f g)) (maximalIdeal (Y f g)) (map_maximalIdeal_le l)
    (adicCompletionMap_of_map_le a (m F f g) (maximalIdeal (X F f g)) hA x)) =
      evalₐ (maximalIdeal (Y f g)) k (adicCompletionMap_of_map_le b
        (n f g) (maximalIdeal (Y f g)) hB (adicCompletionMap_of_map_le (p F f g)
          (m F f g) (n f g) hp x))
  simp only [adicCompletionMap_of_map_le_eval]
  rw [← hr]
  simp only [Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (Localization.localRingHom_to_map
    (m F f g) (n f g) (p F f g) (ideal_eq F f g) r)

/-- The completed local comparison is bijective when the two original completed
retained branch maps are bijective. -/
theorem actualPinchOriginLocalCompletionMap_bijective
    (hOld : f.comp F ≠ g.comp F) (hNew : f ≠ g)
    (hf : Function.Bijective (actualPinchBranchCompletionMap F f))
    (hg : Function.Bijective (actualPinchBranchCompletionMap F g)) :
    Function.Bijective (actualPinchOriginLocalCompletionMap F f g) := by
  have hGlobal := actualTwoRationalPointsPinchCompletionMap_bijective F f g hOld hNew hf hg
  have hComp : Function.Bijective (actualPinchOriginLocalCompletionMap F f g ∘ E F f g) := by
    have he : actualPinchOriginLocalCompletionMap F f g ∘ E F f g =
        E' f g ∘ actualTwoRationalPointsPinchCompletionMap F f g :=
      funext (localCompletion_commutes F f g)
    rw [he]
    exact (E' f g).bijective.comp hGlobal
  exact (Function.Bijective.of_comp_iff _ (E F f g).bijective).mp hComp

end WP.AlgebraicGeometry
