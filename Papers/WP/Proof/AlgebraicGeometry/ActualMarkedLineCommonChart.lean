import Papers.WP.Proof.AlgebraicGeometry.RelativeMarkedCommonEtaleIdeal
import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalLineFlat
import Mathlib.RingTheory.RingHom.Etale

/-! A flat affine model of the original marking quotient from its actual common étale chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Algebra

namespace WP.AlgebraicGeometry

variable {R B A M S : Type} [CommRing R] [CommRing B] [CommRing A] [CommRing M] [CommRing S]
  [Algebra B A] [Algebra B M] [Algebra B S] [IsNoetherianRing S]

/-- A genuine common marked étale chart whose model has its canonical marking
line gives a flat original chart with the original coefficient quotient line. -/
theorem actualMarkedLine_of_commonEtaleAffine
    (I : Ideal R) (f : R →+* A) (hf : f.Flat)
    (p : A →ₐ[B] B) (o : M →ₐ[B] B) (q : S →ₐ[B] B)
    (j : A →ₐ[B] S) (k : M →ₐ[B] S) (hj : j.toRingHom.Etale) (hk : k.toRingHom.Etale)
    (hI : I.map f = RingHom.ker p.toRingHom) (hp : q.comp j = p) (ho : q.comp k = o)
    [Module.FinitePresentation M (RingHom.ker o.toRingHom)]
    (e : IdealDualCoefficientCokernel (RingHom.ker o.toRingHom) ≃ₗ[
      M ⧸ RingHom.ker o.toRingHom] M ⧸ RingHom.ker o.toRingHom) :
    ∃ (T : Type) (_ : CommRing T) (a : R →+* T) (b : T →+* B),
      a.Flat ∧ b.comp a = p.toRingHom.comp f ∧ RingHom.ker b = I.map a ∧
      Nonempty (IdealDualCoefficientCokernel (I.map a) ≃ₗ[T ⧸ I.map a] T ⧸ I.map a) := by
  have hjF := (RingHom.Etale.iff_flat_and_formallyUnramified.mp hj).1
  have hkF := (RingHom.Etale.iff_flat_and_formallyUnramified.mp hk).1
  let : Algebra A S := j.toRingHom.toAlgebra
  let : Algebra M S := k.toRingHom.toAlgebra
  have hjE : j.toRingHom.FormallyEtale := by
    let : Algebra.Etale A S := hj
    change Algebra.FormallyEtale A S
    infer_instance
  have hkE : k.toRingHom.FormallyEtale := by
    let : Algebra.Etale M S := hk
    change Algebra.FormallyEtale M S
    infer_instance
  obtain ⟨d, _, q', c, _, hq', q'', hq'', hLeft, hRight⟩ :=
    relativeMarkedCommonEtaleIdeal p o q j k hjE hkE hp ho
  let S' := Localization.Away d
  let T := Localization.Away c
  let u : S →+* T := (algebraMap S' T).comp (algebraMap S S')
  let a : R →+* T := (u.comp j.toRingHom).comp f
  let b : T →+* B := q''.toRingHom
  have hu : u.Flat := ((RingHom.flat_algebraMap_iff (R := S) (S := S')).mpr
    (IsLocalization.flat S' (Submonoid.powers d))).comp
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T (Submonoid.powers c)))
  have ha : RingHom.ker b = I.map a := by
    change RingHom.ker b = I.map ((u.comp j.toRingHom).comp f)
    rw [← Ideal.map_map, hI]
    exact hLeft
  have hb : b.comp a = p.toRingHom.comp f := by
    ext x
    change q'' (algebraMap S' T (algebraMap S S' (j (f x)))) = p (f x)
    rw [hq'', hq']
    exact AlgHom.congr_fun hp (f x)
  let l : M →+* T := u.comp k.toRingHom
  have hl : l.Flat := hkF.comp hu
  let aM : Algebra M T := l.toAlgebra
  have hM : @Module.Flat M T _ _ (@Algebra.toModule M T _ _ aM) := hl
  have hLine : Nonempty (IdealDualCoefficientCokernel (I.map a) ≃ₗ[T ⧸ I.map a] T ⧸ I.map a) := by
    have he : I.map a = (RingHom.ker o.toRingHom).map l := ha.symm.trans hRight
    rw [he]
    exact ⟨@idealDualCanonicalLineFlat M _ (RingHom.ker o.toRingHom) T _ aM hM _ e⟩
  exact ⟨T, inferInstance, a, b, hf.comp (hjF.comp hu), hb, ha, hLine⟩

end WP.AlgebraicGeometry
