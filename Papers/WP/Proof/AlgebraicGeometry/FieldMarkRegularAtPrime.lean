import Papers.WP.Proof.AlgebraicGeometry.RelativeEtaleMarkedSectionIdeal
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Localization

/-! The actual rational mark's ideal in the local ring of an affine field fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace WP.AlgebraicGeometry

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (ε : A →ₐ[K] K)

private abbrev I := RingHom.ker ε.toRingHom
private instance rationalMarkPrime : (I ε).IsPrime := RingHom.ker_isPrime ε.toRingHom
private abbrev L := Localization.AtPrime (I ε)

/-- The original rational field mark has a regular principal ideal in the
actual local ring of its affine fibre. -/
def fieldMarkRegularAtPrime : Prop :=
  ∃ g : L ε, (I ε).map (algebraMap A (L ε)) = Ideal.span {g} ∧ g ∈ nonZeroDivisorsRight (L ε)

/-- A regular principal ideal on an actual affine field chart stays regular and
principal in the local ring of the same mark. -/
theorem fieldMarkRegularAtPrime_of_regularPrincipal (g : A) (hg : I ε = Ideal.span {g})
    (hReg : g ∈ nonZeroDivisorsRight A) : fieldMarkRegularAtPrime ε := by
  let a := algebraMap A (L ε)
  refine ⟨a g, ?_, ?_⟩
  · change (I ε).map a = Ideal.span {a g}
    exact (congrArg (fun J : Ideal A => J.map a) hg).trans (by rw [Ideal.map_span, Set.image_singleton])
  · let : Module.Flat A (L ε) := IsLocalization.flat _ (I ε).primeCompl
    have hg' : g ∈ nonZeroDivisors A := by
      rw [mem_nonZeroDivisors_iff', nonZeroDivisorsLeft_eq_right]
      exact ⟨hReg, hReg⟩
    have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := L ε) hg'
    rw [mem_nonZeroDivisorsRight_iff]
    intro x hx
    apply h
    simp only [Algebra.smul_def, mul_zero]
    exact (mul_comm _ _).trans hx

/-- Restriction to a genuine principal chart containing the rational mark
changes neither its actual local ring nor regular principality of its ideal. -/
theorem fieldMarkRegularAtPrime_of_principalChart
    (d : A) (q : Localization.Away d →ₐ[K] K)
    (h : q.comp (IsScalarTower.toAlgHom K A (Localization.Away d)) = ε)
    (hKer : RingHom.ker q.toRingHom = (I ε).map (algebraMap A (Localization.Away d)))
    (hReg : fieldMarkRegularAtPrime q) : fieldMarkRegularAtPrime ε := by
  let D := Localization.Away d
  let P := I ε
  let Q := I q
  let T := L q
  have hComap : Q.comap (algebraMap A D) = P := by
    rw [RingHom.comap_ker]
    exact congrArg (fun j : A →ₐ[K] K => RingHom.ker j.toRingHom) h
  have hMon : (Q.comap (algebraMap A D)).primeCompl = P.primeCompl := by
    ext x
    change x ∉ Q.comap (algebraMap A D) ↔ x ∉ P
    rw [hComap]
  let : IsLocalization P.primeCompl T := by
    rw [← hMon]
    exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (S := D) (T := T) (Submonoid.powers d) Q
  let e := IsLocalization.algEquiv P.primeCompl (L ε) T
  obtain ⟨g, hg, hg'⟩ := hReg
  refine ⟨e.symm g, ?_, ?_⟩
  · have hEq : ((I ε).map (algebraMap A (L ε))).map e.toRingHom =
        (I q).map (algebraMap D T) := by
      have hQ : (I q).map (algebraMap D T) =
          ((I ε).map (algebraMap A D)).map (algebraMap D T) :=
        congrArg (fun J : Ideal D => J.map (algebraMap D T)) hKer
      rw [hQ, Ideal.map_map, Ideal.map_map, ← IsScalarTower.algebraMap_eq A D T]
      exact congrArg ((I ε).map ·) (RingHom.ext e.commutes)
    have hMap : ((I ε).map (algebraMap A (L ε))).map e.toRingHom =
        (Ideal.span {e.symm g}).map e.toRingHom := by
      rw [hEq, hg, Ideal.map_span, Set.image_singleton]
      change Ideal.span {g} = Ideal.span {e (e.symm g)}
      rw [e.apply_symm_apply]
    have hBack := congrArg (Ideal.map e.symm.toRingHom) hMap
    have hId : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ := RingHom.ext e.symm_apply_apply
    simpa only [Ideal.map_map, ← RingHom.comp_assoc, hId, RingHom.id_comp, Ideal.map_id] using hBack
  · rw [mem_nonZeroDivisorsRight_iff] at hg' ⊢
    intro x hx
    apply e.injective
    rw [map_zero]
    apply hg' (e x)
    have h := congrArg e hx
    rw [map_mul, e.apply_symm_apply, map_zero] at h
    exact h

end WP.AlgebraicGeometry
