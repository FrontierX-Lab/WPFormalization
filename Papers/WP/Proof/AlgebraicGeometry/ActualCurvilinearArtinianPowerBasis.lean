import Papers.WP.Proof.AlgebraicGeometry.ActualCoprimeMonogenicProduct
import Mathlib.RingTheory.Artinian.Ring

/-! A true finite Artinian algebra with curvilinear local factors has
an original power basis over a characteristic-zero ground field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial

namespace WP.AlgebraicGeometry

variable {K : Type} [Field K]

set_option maxHeartbeats 850000 in
-- Both translations are verified on the literal original adjoined root.
/-- Translating the original nilpotent coordinate to a specified residue
root gives the actual shifted monic algebra. -/
def actualTruncatedPolynomialShift (s : K) (n : ℕ) :
    AdjoinRoot ((X : K[X]) ^ n) ≃ₐ[K] AdjoinRoot ((X - C s) ^ n) := by
  let p := (X : K[X]) ^ n
  let q := (X - C s) ^ n
  let a := AdjoinRoot.root p
  let b := AdjoinRoot.root q
  have ha : a ^ n = 0 := by
    have h := AdjoinRoot.aeval_eq (f := p) p
    rw [AdjoinRoot.mk_eq_zero.mpr (show p ∣ p from dvd_rfl)] at h
    change aeval a ((X : K[X]) ^ n) = 0 at h
    simpa only [aeval_X_pow] using h
  have hb : (b - algebraMap K (AdjoinRoot q) s) ^ n = 0 := by
    have h := AdjoinRoot.aeval_eq (f := q) q
    rw [AdjoinRoot.mk_eq_zero.mpr (show q ∣ q from dvd_rfl)] at h
    change aeval b ((X - C s) ^ n) = 0 at h
    rwa [map_pow, map_sub, aeval_X, aeval_C] at h
  let f := AdjoinRoot.liftAlgHom p (Algebra.ofId K (AdjoinRoot q))
    (b - algebraMap K (AdjoinRoot q) s) (by
      change aeval (b - algebraMap K (AdjoinRoot q) s) ((X : K[X]) ^ n) = 0
      rwa [aeval_X_pow])
  let g := AdjoinRoot.liftAlgHom q (Algebra.ofId K (AdjoinRoot p))
    (a + algebraMap K (AdjoinRoot p) s) (by
      change aeval (a + algebraMap K (AdjoinRoot p) s) ((X - C s) ^ n) = 0
      rwa [map_pow, map_sub, aeval_X, aeval_C, add_sub_cancel_right])
  have hf : f a = b - algebraMap K (AdjoinRoot q) s := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hg : g b = a + algebraMap K (AdjoinRoot p) s := AdjoinRoot.liftAlgHom_root _ _ _ _
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · ext
    change f (g b) = b
    rw [hg, map_add, hf, AlgHom.commutes, sub_add_cancel]
  · ext
    change g (f a) = a
    rw [hf, map_sub, hg, AlgHom.commutes, add_sub_cancel_right]

variable {A : Type} [CommRing A] [Algebra K A] [IsArtinianRing A]

/-- The original Artinian ring is the product of its original
maximal-ideal power factors at a common nilpotent bound. -/
theorem actualArtinianPowerFactors :
    ∃ n : ℕ, 0 < n ∧ Nonempty (A ≃ₐ[K] (∀ i : MaximalSpectrum A, A ⧸ i.asIdeal ^ n)) := by
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := A)
  have hn' : nilradical A ^ (n + 1) = ⊥ := by
    change nilradical A ^ (n + 1) = 0
    rw [pow_succ, hn, zero_mul]
  let e := (Ideal.quotientEquivAlgOfEq A hn'.symm).trans
    (IsArtinianRing.quotNilradicalPowEquivPi A (n + 1))
  exact ⟨n + 1, Nat.succ_pos n, ⟨((AlgEquiv.quotientBot A A).symm.trans e).restrictScalars K⟩⟩

set_option maxHeartbeats 1250000 in
-- Shift the different true local generators to distinct scalar roots before applying CRT.
/-- If the original Artinian power factors are genuine truncated
polynomial algebras, the original algebra has an actual power basis. -/
theorem actualCurvilinearArtinianPowerBasis [CharZero K]
    (h : ∀ n : ℕ, 0 < n → ∀ i : MaximalSpectrum A,
      ∃ d : ℕ, Nonempty (AdjoinRoot ((X : K[X]) ^ d) ≃ₐ[K] (A ⧸ i.asIdeal ^ n))) :
    Nonempty (PowerBasis K A) := by
  classical
  let I := MaximalSpectrum A
  let := Fintype.ofFinite I
  let j := Fintype.equivFin I
  let s (i : I) : K := ((j i).val : K)
  have hs : Function.Injective s := Nat.cast_injective.comp (Fin.val_injective.comp j.injective)
  obtain ⟨n, hn, ⟨e⟩⟩ := actualArtinianPowerFactors (K := K) (A := A)
  choose d hd using h n hn
  let F (i : I) := (X - C (s i)) ^ d i
  let U (i : I) : AdjoinRoot (F i) ≃ₐ[K] (A ⧸ i.asIdeal ^ n) :=
    (actualTruncatedPolynomialShift (s i) (d i)).symm.trans (Classical.choice (hd i))
  exact ⟨(actualDistinctRootResidualProductPowerBasis s hs d).map
    ((AlgEquiv.piCongrRight U).trans e.symm)⟩

end WP.AlgebraicGeometry
