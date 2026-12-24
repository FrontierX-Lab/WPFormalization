import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceEtaleLifts
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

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

variable (a : ℂ →+* R) (f : R →+* S) (w : S →+* ℂ)

def restriction : tangent (f.comp a) w →ₗ[ℂ] tangent a (w.comp f) where
  toFun D := ⟨D.val ∘ f, fun x y => by simp only [Function.comp_apply, map_add, D.property.1],
    fun x y => by simp only [Function.comp_apply, map_mul, D.property.2.1, RingHom.comp_apply],
    D.property.2.2⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def dual {B : Type} [CommRing B] {c : ℂ →+* B} {k : B →+* ℂ}
    (D : tangent c k) : B →+* ℂ[ε] where
  toFun z := (k z, D.val z)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simpa using D.property.2.2 0)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simpa using D.property.2.2 1)
  map_add' := fun x y => TrivSqZeroExt.ext (map_add k x y) (D.property.1 x y)
  map_mul' := fun x y => TrivSqZeroExt.ext (map_mul k x y) (D.property.2.1 x y)

theorem direction {B : Type} [CommRing B] {c : ℂ →+* B} {k : B →+* ℂ}
    (t : B →+* ℂ[ε]) (hk : ∀ x, (t x).fst = k x)
    (hc : ∀ x, (t (c x)).snd = 0) : ∃ D : tangent c k, D.val = fun x => (t x).snd := by
  refine ⟨⟨_, ?_⟩, rfl⟩
  refine ⟨fun x y => ?_, fun x y => ?_, hc⟩
  · exact congrArg TrivSqZeroExt.snd (map_add t x y)
  exact (congrArg TrivSqZeroExt.snd (map_mul t x y)).trans (by
    rw [DualNumber.snd_mul, hk, hk]
    rfl)

theorem etale (h : f.Etale) : finrank ℂ (tangent (f.comp a) w) =
    finrank ℂ (tangent a (w.comp f)) := by
  let : Algebra R S := f.toAlgebra
  let : Algebra.Etale R S := RingHom.etale_algebraMap.mp h
  let : Algebra R ℂ := (w.comp f).toAlgebra
  let u : S →ₐ[R] ℂ := ⟨w, fun _ => rfl⟩
  let q := (fstHom ℂ ℂ ℂ).toRingHom
  have hq : IsNilpotent (RingHom.ker q) := by
    refine ⟨2, ?_⟩
    change RingHom.ker q ^ 2 = ⊥
    rw [pow_two, eq_bot_iff]
    apply Ideal.mul_le.mpr
    intro x hx y hy
    change x.fst = 0 at hx
    change y.fst = 0 at hy
    change x * y = 0
    exact TrivSqZeroExt.ext (by simp [hx]) (by simp [hx, hy])
  suffices he : Function.Bijective (restriction a f w) from
    (LinearEquiv.ofBijective _ he).finrank_eq
  constructor
  · intro D E hDE
    let : Algebra R ℂ[ε] := (dual (restriction a f w D)).toAlgebra
    let t : S →ₐ[R] ℂ[ε] := ⟨dual D, fun _ => rfl⟩
    let z : S →ₐ[R] ℂ[ε] :=
      ⟨dual E, fun x => TrivSqZeroExt.ext rfl (congrFun (congrArg Subtype.val hDE.symm) x)⟩
    have e := Algebra.FormallyUnramified.ext' q hq t z (fun _ => rfl)
    exact Subtype.ext (funext fun x => congrArg (fun g => (g x).snd) e)
  intro D
  let : Algebra R ℂ[ε] := (dual D).toAlgebra
  let v : ℂ[ε] →ₐ[R] ℂ := ⟨q, fun _ => rfl⟩
  have hv : Function.Surjective v := fun x => ⟨(x, 0), rfl⟩
  let t := Algebra.FormallySmooth.liftOfSurjective u v hv hq
  have hd (x : R) : t (f x) = dual D x := t.commutes x
  have ht (x : S) : (t x).fst = w x := Algebra.FormallySmooth.liftOfSurjective_apply u v hv hq x
  obtain ⟨E, hE⟩ := direction (c := f.comp a) t.toRingHom ht
    (fun x => (congrArg TrivSqZeroExt.snd (hd (a x))).trans (D.property.2.2 x))
  exact ⟨E, Subtype.ext (funext fun x =>
    (congrFun hE (f x)).trans (congrArg TrivSqZeroExt.snd (hd x)))⟩

end Tangent

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
