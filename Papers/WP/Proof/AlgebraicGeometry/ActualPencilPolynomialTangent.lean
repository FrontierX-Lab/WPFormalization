import Papers.WP.Proof.AlgebraicGeometry.ActualPencilEtaleTangent

/-! Tangent dimensions in local relative affine coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module MvPolynomial TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

variable {R S : Type} [CommRing R] [CommRing S]

namespace Tangent

theorem polynomial {n : ℕ} (a : ℂ →+* R) (w : MvPolynomial (Fin n) R →+* ℂ)
    [Module.Finite ℂ (tangent a (w.comp C))] :
    finrank ℂ (tangent (C.comp a) w) = finrank ℂ (tangent a (w.comp C)) + n := by
  let u := LinearMap.pi fun i : Fin n => evaluate (C.comp a) w (X i)
  let l := (restriction a C w).prod u
  suffices he : Function.Bijective l by
    rw [(LinearEquiv.ofBijective _ he).finrank_eq, finrank_prod, finrank_pi, Fintype.card_fin]
  constructor
  · intro D E hDE
    have ht : dual D = dual E := by
      apply MvPolynomial.ringHom_ext
      · intro x
        exact TrivSqZeroExt.ext rfl
          (congrFun (congrArg Subtype.val (congrArg Prod.fst hDE)) x)
      intro i
      exact TrivSqZeroExt.ext rfl (congrFun (congrArg Prod.snd hDE) i)
    exact Subtype.ext (funext fun x => congrArg (fun g => (g x).snd) ht)
  rintro ⟨D, z⟩
  let v (i : Fin n) : ℂ[ε] := (w (X i), z i)
  let t := eval₂Hom (dual D) v
  have hf : (fstHom ℂ ℂ ℂ).toRingHom.comp t = w := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply, eval₂Hom_C]
      rfl
    intro i
    rw [RingHom.comp_apply, eval₂Hom_X']
    rfl
  have hc (x : R) : (t (C x)).snd = D.val x := by
    rw [eval₂Hom_C]
    rfl
  obtain ⟨E, hE⟩ := direction (c := C.comp a) t (fun x => DFunLike.congr_fun hf x)
    (fun x => (hc _).trans (D.property.2.2 x))
  refine ⟨E, Prod.ext (Subtype.ext (funext fun x => (congrFun hE (C x)).trans (hc x))) ?_⟩
  funext i
  change E.val (X i) = z i
  rw [hE]
  exact (congrArg TrivSqZeroExt.snd (eval₂Hom_X' (dual D) v i))

end Tangent

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
