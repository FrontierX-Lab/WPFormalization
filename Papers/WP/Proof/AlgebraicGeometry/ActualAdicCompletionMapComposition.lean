import Papers.WP.Proof.AlgebraicGeometry.RelativeAdicCompletionMap

/-! The original completion maps compose along the original ring maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion

namespace WP.AlgebraicGeometry

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Composition of the actual adic maps is induced by composition of the original ring maps. -/
theorem actualAdicCompletionMap_comp (f : R →+* S) (g : S →+* T)
    (I : Ideal R) (J : Ideal S) (L : Ideal T) (hf : I.map f ≤ J) (hg : J.map g ≤ L)
    (hfg : I.map (g.comp f) ≤ L) :
    (adicCompletionMap_of_map_le g J L hg).comp (adicCompletionMap_of_map_le f I J hf) =
      adicCompletionMap_of_map_le (g.comp f) I L hfg := by
  ext x : 1
  apply AdicCompletion.ext_evalₐ
  intro n
  simp only [RingHom.comp_apply, adicCompletionMap_of_map_le_eval]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
  rw [← hr, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, RingHom.comp_apply]

end WP.AlgebraicGeometry
