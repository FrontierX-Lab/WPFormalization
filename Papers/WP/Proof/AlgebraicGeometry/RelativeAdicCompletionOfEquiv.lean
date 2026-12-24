import Papers.WP.Proof.AlgebraicGeometry.RelativeAdicCompletionQuotient

/-! Canonical transport of actual maximal-adic completions along a local ring isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion IsLocalRing

namespace WP.AlgebraicGeometry

variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  [IsNoetherianRing R] [IsNoetherianRing S]

local notation "Rc" => AdicCompletion (maximalIdeal R) R
local notation "Sc" => AdicCompletion (maximalIdeal S) S

omit [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S] in
private theorem completion_ringEquiv_ker_map (e : R ≃+* S) :
    (RingHom.ker e.toRingHom).map (algebraMap R Rc) = ⊥ := by
  have hk : RingHom.ker e.toRingHom = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp e.injective
  rw [hk, Ideal.map_bot]

/-- The two actual completions of isomorphic local rings are canonically isomorphic. -/
def localCompletionEquivOfRingEquiv (e : R ≃+* S) : Rc ≃+* Sc := by
  let : IsLocalHom e.toRingHom := .of_surjective _ e.surjective
  exact (RingEquiv.quotientBot Rc).symm.trans ((Ideal.quotEquivOfEq (completion_ringEquiv_ker_map e).symm).trans
    (localCompletionMap_quotientKernelEquiv e.toRingHom e.surjective))

/-- The induced isomorphism acts on original coefficients by the original ring isomorphism. -/
theorem localCompletionEquivOfRingEquiv_coefficient (e : R ≃+* S) (r : R) :
    localCompletionEquivOfRingEquiv e (algebraMap R Rc r) = algebraMap S Sc (e r) := by
  let : IsLocalHom e.toRingHom := .of_surjective _ e.surjective
  simp only [localCompletionEquivOfRingEquiv, RingEquiv.trans_apply, RingEquiv.quotientBot_symm_mk,
    Ideal.quotEquivOfEq_mk]
  exact localCompletionMap_quotientKernelEquiv_mk e.toRingHom e.surjective r

end WP.AlgebraicGeometry
