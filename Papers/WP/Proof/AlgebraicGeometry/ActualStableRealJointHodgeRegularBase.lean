import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.Submodule

/-! Smooth affine algebras over the complex numbers have domain local rings.
A formal section in the completion along the presentation ideal is compared
with the power series completion at a closed point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

open MvPolynomial AdicCompletion

variable {A R : Type} [CommRing A] [CommRing R] {n : ℕ}

private theorem shift [Algebra ℂ A] [Algebra.FiniteType ℂ A] (p : A →ₐ[ℂ] ℂ) :
    ∃ (n : ℕ) (f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A),
      Function.Surjective f ∧ (∀ i, p (f (X i)) = 0) := by
  obtain ⟨n,g,hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℂ A)
  let c := fun i => p (g (X i))
  let f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A := aeval (fun i => g (X i) - algebraMap ℂ A (c i))
  let t : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    aeval (fun i => X i + C (c i))
  have e : f.comp t = g := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [f,t,AlgHom.comp_apply,aeval_X,map_add,aeval_C,sub_add_cancel]
  refine ⟨n,f,?_,?_⟩
  · intro a
    obtain ⟨r,rfl⟩ := hg a
    exact ⟨t r, DFunLike.congr_fun e r⟩
  intro i
  simp [f,c]

private theorem vars_ideals [Algebra ℂ A] (p : A →ₐ[ℂ] ℂ)
    (f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hp : ∀ i, p (f (X i)) = 0) :
    RingHom.ker f ≤ idealOfVars (Fin n) ℂ ∧
      (idealOfVars (Fin n) ℂ).map f ≤ RingHom.ker p := by
  constructor
  · intro r hr
    have h : r - C (p (f r)) ∈ idealOfVars (Fin n) ℂ := by
      clear hr
      induction r using MvPolynomial.induction_on with
      | C a =>
        have e : f (C a) = algebraMap ℂ A a := f.commutes a
        simp [e]
      | add r s h k =>
        rw [map_add,map_add,map_add,add_sub_add_comm]
        exact Ideal.add_mem _ h k
      | mul_X r i _ =>
        rw [map_mul,map_mul,hp,mul_zero,map_zero,sub_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)
    rw [RingHom.mem_ker] at hr
    simpa only [hr,map_zero,sub_zero] using h
  rw [Ideal.map_le_iff_le_comap,idealOfVars,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  exact hp i

private def widen {I J : Ideal R} (h : I ≤ J) (u : AdicCauchySequence I R) :
    AdicCauchySequence J R :=
  ⟨u.val, fun {m n} hmn => SModEq.mono
    (by simpa using pow_le_pow_left' h m) (u.property hmn)⟩

private theorem widen_mul {I J : Ideal R} (h : I ≤ J) (u v : AdicCauchySequence I R)
    (he : mk I R u * mk I R v = 0) :
    mk J R (widen h u) * mk J R (widen h v) = 0 := by
  apply ext_evalₐ
  intro k
  have ha := congrArg (evalₐ I k) he
  rw [map_mul,evalₐ_mk,evalₐ_mk,← map_mul,map_zero,Ideal.Quotient.eq_zero_iff_mem] at ha ⊢
  exact pow_le_pow_left' h k ha

private theorem proj [Algebra ℂ R] [Algebra ℂ A] {f : R →ₐ[ℂ] A}
    (hf : Function.Surjective f) (u : AdicCauchySequence (RingHom.ker f) R) (k : ℕ) :
    kerProj hf (mk _ _ u) = f (u.val (k+1)) := by
  have h := AdicCompletion.Ideal.mk_eq_mk (RingHom.ker f) (Nat.succ_le_succ (Nat.zero_le k)) u
  have e : evalOneₐ (RingHom.ker f) (mk _ _ u) =
      Ideal.Quotient.mk (RingHom.ker f) (u.val (k+1)) := by
    rw [← factorₐ_evalₐ_one, evalₐ_mk, ← h, Ideal.Quotient.factor_mk]
  rw [kerProj, AlgHom.comp_apply]
  change (Ideal.quotientKerAlgEquivOfSurjective hf)
      (evalOneₐ (RingHom.ker f) (mk _ _ u)) = _
  rw [e]
  rfl

private theorem vanish [Algebra ℂ R] [Algebra ℂ A] [IsNoetherianRing A]
    {f : R →ₐ[ℂ] A} (hf : Function.Surjective f)
    {J : Ideal R} (h : RingHom.ker f ≤ J) {Q : Ideal A} [Q.IsPrime] (hq : J.map f ≤ Q)
    (u : AdicCauchySequence (RingHom.ker f) R) (he : mk J R (widen h u) = 0) :
    algebraMap A (Localization.AtPrime Q) (kerProj hf (mk _ _ u)) = 0 := by
  let T := Localization.AtPrime Q
  let m := IsLocalRing.maximalIdeal T
  have H : algebraMap A T (kerProj hf (mk _ _ u)) ∈ ⨅ k : ℕ, m ^ k := by
    apply Ideal.mem_iInf.mpr
    intro k
    have ha := congrArg (evalₐ J (k+1)) he
    rw [evalₐ_mk,map_zero,Ideal.Quotient.eq_zero_iff_mem] at ha
    have hb : u.val (k+1) ∈ J ^ k := Ideal.pow_le_pow_right k.le_succ ha
    have hc := Ideal.mem_map_of_mem f hb
    rw [Ideal.map_pow] at hc
    have hd : f (u.val (k+1)) ∈ Q ^ k := pow_le_pow_left' hq k hc
    have ht := Ideal.mem_map_of_mem (algebraMap A T) hd
    rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal] at ht
    rw [proj hf u k]
    exact ht
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal T).ne_top,
    Ideal.mem_bot] at H

local instance kernelPrime [Algebra ℂ A] (p : A →ₐ[ℂ] ℂ) :
    (RingHom.ker p).IsPrime := RingHom.ker_isPrime p

theorem point_zero [Algebra ℂ A] [Algebra.Smooth ℂ A] (p : A →ₐ[ℂ] ℂ)
    {x y : A} (e : x * y = 0) :
    algebraMap A (Localization.AtPrime (RingHom.ker p)) x = 0 ∨
    algebraMap A (Localization.AtPrime (RingHom.ker p)) y = 0 := by
  let _ := Algebra.FiniteType.isNoetherianRing ℂ A
  obtain ⟨n,f,hf,hX⟩ := shift p
  obtain ⟨h,hq⟩ := vars_ideals p f hX
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_kerProj_comp_eq_id f hf
  obtain ⟨u,hu⟩ := mk_surjective _ _ (g x)
  obtain ⟨v,hv⟩ := mk_surjective _ _ (g y)
  have hz : mk _ _ u * mk _ _ v = 0 := by rw [hu,hv,← map_mul,e,map_zero]
  have hw := widen_mul h u v hz
  let t := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) ℂ).symm
  have hzero := congrArg t hw
  rw [map_mul, map_zero] at hzero
  rcases mul_eq_zero.mp hzero with e1|e2
  · have he := vanish hf h hq u (t.injective (e1.trans (map_zero t).symm))
    rw [hu] at he
    have hpx : kerProj hf (g x) = x := DFunLike.congr_fun hg x
    rw [hpx] at he
    exact Or.inl he
  have he := vanish hf h hq v (t.injective (e2.trans (map_zero t).symm))
  rw [hv] at he
  have hpy : kerProj hf (g y) = y := DFunLike.congr_fun hg y
  rw [hpy] at he
  exact Or.inr he

end WP.AlgebraicGeometry.MarkedCurves.Hodge
