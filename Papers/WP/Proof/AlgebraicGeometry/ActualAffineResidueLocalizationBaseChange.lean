import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Away.Basic

/-! A base change of the original affine map remains an isomorphism on an actual
principal localization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct

namespace WP.AlgebraicGeometry

variable {R A B K : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing K]
  [Algebra R A] [Algebra R B] [Algebra R K] [Algebra A B] [IsScalarTower R A B]

/-- The genuine relative tensor map stays bijective when the actual affine
map is restricted to the original principal open. -/
theorem affineAlgebra_tensor_awayMap_bijective (a : A)
    (h : Function.Bijective (Algebra.TensorProduct.map (AlgHom.id R K)
      (IsScalarTower.toAlgHom R A B))) :
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id R K)
      (Localization.awayMapₐ (IsScalarTower.toAlgHom R A B) a)) := by
  let f := IsScalarTower.toAlgHom R A B
  let A' := Localization.Away a
  let B' := Localization.Away (f a)
  let A₀ := K ⊗[R] A
  let B₀ := K ⊗[R] B
  let t := (1 : K) ⊗ₜ[R] a
  let f₀ := Algebra.TensorProduct.map (AlgHom.id R K) f
  let f₁ := Algebra.TensorProduct.map (AlgHom.id R K) (Localization.awayMapₐ f a)
  let L := Localization.awayMap f₀.toRingHom t
  let eA := IsLocalization.Away.tensorProductEquivTMulRight R K a A'
  let eB := IsLocalization.Away.tensorProductEquivTMulRight R K (f a) B'
  have hf₀ : f₀ t = (1 : K) ⊗ₜ[R] f a := rfl
  let e : K ⊗[R] B' ≃ₐ[K] Localization.Away (f₀ t) := hf₀.symm ▸ eB
  have hE (x : K) (b : B) :
      e (x ⊗ₜ[R] algebraMap B B' b) = algebraMap B₀ (Localization.Away (f₀ t)) (x ⊗ₜ[R] b) := by
    change eB (x ⊗ₜ[R] algebraMap B B' b) = _
    exact IsLocalization.Away.tensorProductEquivTMulRight_tmul (R := R) (S := K) B (f a) B' x b
  have hL (z : A₀) : L (algebraMap A₀ (Localization.Away t) z) =
      algebraMap B₀ (Localization.Away (f₀ t)) (f₀ z) := by
    dsimp only [L,Localization.awayMap,IsLocalization.Away.map]
    exact IsLocalization.map_eq _ _
  have hc : e.toRingHom.comp (f₁.toRingHom.comp eA.symm.toRingHom) = L := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    apply RingHom.ext
    intro z
    change e (f₁ (eA.symm (algebraMap A₀ (Localization.Away t) z))) =
      L (algebraMap A₀ (Localization.Away t) z)
    rw [hL]
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      have hx : eA.symm (algebraMap A₀ (Localization.Away t) (x ⊗ₜ[R] y)) =
          x ⊗ₜ[R] algebraMap A A' y := by
        apply eA.injective
        rw [eA.apply_symm_apply]
        exact (IsLocalization.Away.tensorProductEquivTMulRight_tmul
          (R := R) (S := K) A a A' x y).symm
      have hAy : Localization.awayMapₐ f a (algebraMap A A' y) = algebraMap B B' (f y) := by
        change IsLocalization.Away.map A' B' f.toRingHom a (algebraMap A A' y) = _
        exact IsLocalization.map_eq _ _
      rw [hx]
      change e (x ⊗ₜ[R] Localization.awayMapₐ f a (algebraMap A A' y)) =
        algebraMap B₀ (Localization.Away (f₀ t)) (x ⊗ₜ[R] f y)
      rw [hAy, hE]
  have hbij : Function.Bijective L := by
    change Function.Bijective (Localization.awayMap f₀.toRingHom t)
    constructor
    · apply Localization.awayMap_injective_iff.mpr
      intro z hz
      exact ⟨0, by simpa using h.1 hz⟩
    · apply Localization.awayMap_surjective_iff.mpr
      intro z
      obtain ⟨x,hx⟩ := h.2 z
      exact ⟨x,0,by simpa using hx⟩
  have hh (z : K ⊗[R] A') : e (f₁ z) = L (eA z) := by
    have he := RingHom.congr_fun hc (eA z)
    change e (f₁ (eA.symm (eA z))) = L (eA z) at he
    rwa [eA.symm_apply_apply] at he
  constructor
  · intro x y hxy
    exact eA.injective (hbij.1 ((hh x).symm.trans ((congrArg e hxy).trans (hh y))))
  · intro z
    obtain ⟨x,hx⟩ := hbij.2 (e z)
    refine ⟨eA.symm x, e.injective ?_⟩
    rw [hh,eA.apply_symm_apply,hx]

end WP.AlgebraicGeometry
