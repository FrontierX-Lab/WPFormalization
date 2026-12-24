import Papers.WP.Proof.AlgebraicGeometry.ActualBranchFiniteDomain

/-! Lying over finitely many generic points gives finitely many source components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem FiniteLifts.quotient (h : FiniteLifts A B) (P : Ideal B) :
    FiniteLifts A (B ⧸ P) := by
  intro L _ _ g
  let v (f : B ⧸ P →+* L) := f.comp (Ideal.Quotient.mk P)
  apply (h L g).of_injOn (f := v)
  · intro f hf
    exact hf
  intro f _ f' _ he
  apply RingHom.ext
  intro x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun he b

variable [Algebra.IsIntegral A B]

theorem FiniteLifts.primes (h : FiniteLifts A B) (p : Ideal A) [p.IsPrime] :
    (p.primesOver B).Finite := by
  let L := AlgebraicClosure (FractionRing (A ⧸ p))
  have : FaithfulSMul (A ⧸ p) L := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    rw [IsScalarTower.algebraMap_eq (A ⧸ p) (FractionRing (A ⧸ p)) L]
    exact (algebraMap (FractionRing (A ⧸ p)) L).injective.comp (IsFractionRing.injective _ _)
  let g := (algebraMap (A ⧸ p) L).comp (algebraMap A (A ⧸ p))
  apply ((h L g).image (fun f => RingHom.ker f)).subset
  intro P hP
  have : P.IsPrime := hP.1
  have : P.LiesOver p := hP.2
  let f : B ⧸ P →ₐ[A ⧸ p] L := IsAlgClosed.lift
  have hf : Function.Injective f := by
    intro x y he
    apply sub_eq_zero.mp
    by_contra hne
    have ht := Ideal.under_ne_bot_of_integral_mem hne
      (show x - y ∈ RingHom.ker f.toRingHom from by
        change f (x - y) = 0
        rw [map_sub, he, sub_self])
      (Algebra.IsIntegral.isIntegral (R := A ⧸ p) _)
    apply ht
    apply eq_bot_iff.mpr
    intro a ha
    change f (algebraMap (A ⧸ p) (B ⧸ P) a) = 0 at ha
    rw [f.commutes] at ha
    exact (FaithfulSMul.algebraMap_injective (A ⧸ p) L) (ha.trans (map_zero _).symm)
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk P), ?_, ?_⟩
  · apply RingHom.ext
    intro a
    change f (algebraMap A (B ⧸ P) a) = g a
    rw [IsScalarTower.algebraMap_apply A (A ⧸ p) (B ⧸ P), f.commutes]
    rfl
  exact (RingHom.ker_comp_of_injective (Ideal.Quotient.mk P)
    (f := f.toRingHom) hf).trans Ideal.mk_ker

omit [Algebra.IsIntegral A B] in
theorem under_minimal [Algebra.HasGoingDown A B] {P : Ideal B} (hP : P ∈ minimalPrimes B) :
    P.under A ∈ minimalPrimes A := by
  have : P.IsPrime := hP.1.1
  refine ⟨⟨inferInstance, bot_le⟩, ?_⟩
  intro p hp h
  have : p.IsPrime := hp.1
  obtain ⟨Q, hQ, hQ', hqp⟩ := Ideal.exists_ideal_le_liesOver_of_le P h
  have h' : P ≤ Q := hP.2 ⟨hQ', bot_le⟩ hQ
  exact (Ideal.comap_mono h').trans_eq ((Ideal.liesOver_iff Q p).mp hqp).symm

theorem FiniteLifts.minimal [IsNoetherianRing A] [Algebra.HasGoingDown A B]
    (h : FiniteLifts A B) : (minimalPrimes B).Finite := by
  have hA := minimalPrimes.finite_of_isNoetherianRing A
  apply (hA.biUnion (t := fun p => p.primesOver B) ?_).subset
  · intro P hP
    exact Set.mem_biUnion (under_minimal (A := A) hP) ⟨hP.1.1, ⟨rfl⟩⟩
  intro p hp
  have : p.IsPrime := hp.1.1
  exact h.primes p


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
