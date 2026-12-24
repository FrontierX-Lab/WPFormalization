import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceResidualParameter

/-! Specialization from the affine presentation to the residual line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Polynomial IsLocalRing
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {V k : Type} [CommRing V] [Field k]

variable {S : Type} [CommRing S] [Algebra k[X] S] [IsLocalization.AtPrime S (centre k)]

variable [IsLocalRing V] (f : V →+* k) (hf : Surjective f)
    (hk : RingHom.ker f = maximalIdeal V)
    {R : Type} [CommRing R] [Algebra V[X] R] [IsLocalization.AtPrime R (above f)]

include hf hk in
theorem chart_residue :
    ∃ j : R →+* S, Surjective j ∧
      (∀ p : V[X], j (algebraMap V[X] R p) = algebraMap k[X] S (p.map f)) ∧
      ∀ p : V[X], j (algebraMap V[X] R p) = 0 ↔ p ∈ Ideal.map C (maximalIdeal V) := by
  obtain ⟨j,hj,he⟩ := above_lift (R := R) (S := S) f hf
  refine ⟨j,hj,he,?_⟩
  intro p
  rw [he,map_eq_zero_iff _ centre_inj,← hk,← ker_mapRingHom]
  rfl

omit [IsLocalRing V] in
theorem special_locus (s : V[X]) (hs : IsUnit (s.eval 0)) :
    s ∈ (above f).primeCompl ∧ s.map f ∈ (centre k).primeCompl := by
  have h : s ∈ (above f).primeCompl := fun e =>
    (hs.map f).ne_zero ((mem_above f s).mp e)
  exact ⟨h,h⟩

theorem localize_open {A U W : Type} [CommRing A] [CommRing U] [CommRing W]
    (P : Ideal A) [P.IsPrime] (s : A) (hs : s ∈ P.primeCompl)
    [Algebra A U] [IsLocalization.Away s U] [Algebra A W] [IsLocalization.AtPrime W P]
    [Algebra U W] [IsScalarTower A U W] :
    IsLocalization (Algebra.algebraMapSubmonoid U P.primeCompl) W :=
  IsLocalization.isLocalization_of_submonoid_le U W (Submonoid.powers s)
    P.primeCompl (Submonoid.powers_le.mpr hs)

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
