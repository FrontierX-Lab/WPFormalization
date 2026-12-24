import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryDirectRestriction

/-! Scalar extension commutes with restriction of the actual logarithmic section algebra. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

variable {S K T : Type} [CommRing S] [CommRing K] [CommRing T]
    [Algebra S K] [Algebra S T]

private theorem pullOnScalars {g n : ℕ}
    (H : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n) (j : K →+* T) :
    (pull H (Spec.map (CommRingCat.ofHom j))).comp (algebraMap K (ringOf H)) =
      (algebraMap T (ringOf (cartesianStableFamily H (Spec.map (CommRingCat.ofHom j))))).comp
        j := by
  apply RingHom.ext
  intro t
  rw [RingHom.comp_apply, RingHom.comp_apply]
  rw [pull_algebraMap]

private theorem algebraEquivOnScalars {B C : Type} [CommRing B] [CommRing C]
    [Algebra T B] [Algebra T C] (e : B ≃ₐ[T] C) :
    e.toRingEquiv.toRingHom.comp (algebraMap T B) = algebraMap T C :=
  RingHom.ext e.commutes

private theorem forwardOnScalars {g n : ℕ}
    {H J : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n} (e : H ≅ J) :
    (forward e).comp (algebraMap T (ringOf H)) = algebraMap T (ringOf J) := by
  rw [← marked_map]
  exact algebraEquivOnScalars (marked e)

private theorem cancelSquare {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (u : B →+* D) (b : C →+* D) (r : B →+* C)
    (hb : Function.Injective b) (hr : b.comp r = u)
    (i : A →+* B) (j : A →+* C) (h : u.comp i = b.comp j) :
    r.comp i = j := by
  apply RingHom.ext
  intro x
  apply hb
  rw [RingHom.comp_apply, ← RingHom.comp_apply, hr]
  exact DFunLike.congr_fun h x

private theorem tensorNaturality
    {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra S A] [Algebra K B] [Algebra T C] [Algebra T D]
    (k : K →ₐ[S] T) (α : K ⊗[S] A ≃ₐ[K] B) (β : T ⊗[S] A ≃ₐ[T] C)
    (f : A →+* B) (j : A →+* C) (b : C →+* D) (u : B →+* D)
    (hα : ∀ t x, α (t ⊗ₜ[S] x) = t • f x) (hβ : ∀ t x, β (t ⊗ₜ[S] x) = t • j x)
    (hc : u.comp f = b.comp j)
    (hu : u.comp (algebraMap K B) = (algebraMap T D).comp k.toRingHom)
    (hv : b.comp (algebraMap T C) = algebraMap T D) :
    u.comp α.toRingEquiv.toRingHom = b.comp
      (β.toRingEquiv.toRingHom.comp (Algebra.TensorProduct.map k (AlgHom.id S A)).toRingHom) := by
  apply RingHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t x =>
    change u (α (t ⊗ₜ[S] x)) = b (β (k t ⊗ₜ[S] x))
    have h₁ : u (algebraMap K B t) = algebraMap T D (k t) := DFunLike.congr_fun hu t
    have h₂ : b (algebraMap T C (k t)) = algebraMap T D (k t) := DFunLike.congr_fun hv _
    rw [hα, hβ, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, h₁, h₂]
    exact congrArg (algebraMap T D (k t) * ·) (DFunLike.congr_fun hc x)

variable [Module.Flat S K] [Module.Flat S T]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

local notation "p" => Spec.map (CommRingCat.ofHom (algebraMap S K))
local notation "q" => Spec.map (CommRingCat.ofHom (algebraMap S T))

/-- Restricting framed sections from a pair to a triple amounts to changing the
coefficient tensor factor along the prescribed ground map. -/
theorem restriction_changeRing
    (k : K →ₐ[S] T)
    (w : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of K))
    (hw : Spec.map (CommRingCat.ofHom k.toRingHom) = w)
    (h : w ≫ p = q) :
    (restriction F p w q h).comp (changeRing (S := K) F).toRingEquiv.toRingHom =
      (changeRing (S := T) F).toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.map k (AlgHom.id S (ringOf F))).toRingHom := by
  subst w
  let : Algebra K T := k.toRingHom.toAlgebra
  let : IsScalarTower S K T := IsScalarTower.of_algebraMap_eq fun s => (k.commutes s).symm
  let w := Spec.map (CommRingCat.ofHom k.toRingHom)
  let b := cartesianStableFamilyDirectToIterated F p w q h
  have hc := pull_comp (S := K) (T := T) F h
  have f₀ := tensorNaturality
    (D := ringOf (cartesianStableFamily (cartesianStableFamily F p) w))
    k (changeRing (S := K) F) (changeRing (S := T) F)
  have f₁ := f₀ (pull F p) (pull F q) (forward b)
    (pull (cartesianStableFamily F p) w)
  have f₂ := f₁ (changeRing_tmul (S := K) F) (changeRing_tmul (S := T) F)
  have f₃ := f₂ hc
  have h₁ := pullOnScalars (cartesianStableFamily F p) k.toRingHom
  have h₂ := forwardOnScalars b
  have f₄ := f₃ h₁ h₂
  have hr : (forward b).comp (restriction F p w q h) = pull (cartesianStableFamily F p) w := by
    apply RingHom.ext
    intro y
    unfold b
    rw [RingHom.comp_apply, restriction_forward]
  have f₅ := cancelSquare (A := K ⊗[S] (ringOf F)) (pull (cartesianStableFamily F p) w)
    (forward b) (restriction F p w q h) (forward_injective b) hr
  exact f₅ (changeRing (S := K) F).toRingEquiv.toRingHom _ f₄

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
