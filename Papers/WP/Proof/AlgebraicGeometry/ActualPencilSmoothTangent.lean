import Papers.WP.Proof.AlgebraicGeometry.ActualPencilPolynomialTangent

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

/-- An arbitrary base tangent can be lifted, with precisely the prescribed number
of free coordinates. Smoothness of the base itself is not required. -/
theorem relative (a : ℂ →+* R) (f : R →+* S) (w : S →+* ℂ)
    [Module.Finite ℂ (tangent a (w.comp f))] {n : ℕ}
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) f) :
    finrank ℂ (tangent (f.comp a) w) = finrank ℂ (tangent a (w.comp f)) + n := by
  obtain ⟨U, hU, hstd⟩ := h
  have hp : ∃ x ∈ U, w x ≠ 0 := by
    by_contra! he
    exact RingHom.ker_ne_top w (top_unique (hU ▸ Ideal.span_le.mpr he))
  obtain ⟨x, hx, he⟩ := hp
  let l := algebraMap S (Localization.Away x)
  let v := IsLocalization.Away.lift (S := Localization.Away x) x (isUnit_iff_ne_zero.mpr he)
  have hv : v.comp l = w := by
    exact RingHom.ext (fun z => IsLocalization.Away.lift_eq
      (S := Localization.Away x) x (isUnit_iff_ne_zero.mpr he) z)
  have hl : l.Etale := RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway x)
  obtain ⟨k, hk, hke⟩ := (hstd x hx).exists_etale_mvPolynomial
  change k.comp C = l.comp f at hk
  have h₁ := etale (f.comp a) l v hl
  rw [hv] at h₁
  have h₂ := etale (C.comp a) k v hke
  rw [← RingHom.comp_assoc, hk, RingHom.comp_assoc] at h₂
  have h₃ : (v.comp k).comp C = w.comp f := by
    rw [RingHom.comp_assoc, hk, ← RingHom.comp_assoc, hv]
  have : Module.Finite ℂ (tangent a ((v.comp k).comp C)) := by rw [h₃]; infer_instance
  have h₄ := polynomial a (v.comp k)
  rw [h₃] at h₄
  exact h₁.symm.trans (h₂.trans h₄)

theorem absolute (f : ℂ →+* S) (w : S →+* ℂ) {n : ℕ}
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) f) :
    finrank ℂ (tangent f w) = n := by
  have : Subsingleton (tangent (RingHom.id ℂ) (w.comp f)) :=
    ⟨fun D E => Subtype.ext (funext fun x => (D.property.2.2 x).trans (E.property.2.2 x).symm)⟩
  have h₀ := relative (RingHom.id ℂ) f w h
  rw [finrank_zero_of_subsingleton (M := tangent (RingHom.id ℂ) (w.comp f)), zero_add] at h₀
  exact h₀

end Tangent

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
