import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Idempotent maximal ideals of a finite-type affine algebra give
finiteness of its actual field-valued points. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

universe u v

variable {K : Type u} {A : Type v} [Field K] [CommRing A] [Algebra K A]

private theorem prime_isMaximal_of_maximals_idempotent [IsNoetherianRing A]
    (h : ∀ m : Ideal A, m.IsMaximal → m * m = m) (P : PrimeSpectrum A) : P.asIdeal.IsMaximal := by
  obtain ⟨m, hm, hPm⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
  have hLe : (m : Submodule A A) ≤ m • (m : Submodule A A) := by
    rw [show m • (m : Submodule A A) = (m * m : Ideal A) from Ideal.smul_eq_mul _ _, h m hm]
  obtain ⟨r, hr, hKill⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    m m (IsNoetherian.noetherian m) hLe
  have hrm : r ∉ m := by
    intro hmem
    apply hm.ne_top
    exact (Ideal.eq_top_iff_one m).mpr (by simpa using m.sub_mem hmem hr)
  have hmP : m ≤ P.asIdeal := by
    intro a ha
    have hz : r * a = 0 := hKill a ha
    exact (P.isPrime.mem_or_mem_of_mul_eq_zero hz).resolve_left (fun hrP => hrm (hPm hrP))
  exact (le_antisymm hPm hmP).symm ▸ hm

/-- A finite-type field algebra with idempotent maximal ideals has only
finitely many algebra homomorphisms to its coefficient field. -/
theorem finite_actualAffineFieldPoints_of_idempotentMaximalIdeals
    [Algebra.FiniteType K A] (h : ∀ m : Ideal A, m.IsMaximal → m * m = m) :
    Finite (A →ₐ[K] K) := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let : IsArtinianRing A := isArtinianRing_iff_krullDimLE_zero.mpr (by
    rw [Ring.KrullDimLE, Order.krullDimLE_iff, Nat.cast_zero,
      Order.krullDim_nonpos_iff_forall_isMax]
    exact fun P => PrimeSpectrum.isMax_iff.mpr (prime_isMaximal_of_maximals_idempotent h P))
  let : Finite (PrimeSpectrum A) := inferInstance
  let q (f : A →ₐ[K] K) : PrimeSpectrum A :=
    ⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime f.toRingHom⟩
  refine Finite.of_injective q fun f g he => ?_
  have hKer : RingHom.ker f.toRingHom = RingHom.ker g.toRingHom :=
    congrArg PrimeSpectrum.asIdeal he
  apply AlgHom.ext
  intro a
  have hf : a - algebraMap K A (f a) ∈ RingHom.ker f.toRingHom :=
    RingHom.mem_ker.mpr (by simp [f.commutes])
  rw [hKer] at hf
  have hg : g a - f a = 0 := by
    have hZero : g (a - algebraMap K A (f a)) = 0 := RingHom.mem_ker.mp hf
    rw [map_sub, g.commutes] at hZero
    exact hZero
  exact (sub_eq_zero.mp hg).symm

end WP.AlgebraicGeometry.MarkedCurves
