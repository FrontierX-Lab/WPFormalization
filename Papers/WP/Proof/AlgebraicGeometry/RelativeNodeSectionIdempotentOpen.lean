import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeSectionIdealNeighbourhood
import Mathlib.RingTheory.Ideal.IdempotentFG

/-! The original section selects a principal ambient neighbourhood over the original base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra KaehlerDifferential Module

namespace WP.AlgebraicGeometry

/-- The split section picks a principal ambient open over the original base.
The actual translated coordinates generate the section ideal on that open. -/
theorem relativeNodeTranslatedSection_idealOnSectionOpen_of_finiteKernel
    {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [FormallySmooth R A]
    (p : A →ₐ[R] R) (hFG : (RingHom.ker p.toRingHom).FG)
    (c : ι → A) (b : Basis ι A Ω[A⁄R])
    (hc : ∀ i, p (c i) = 0) (hBasis : ∀ i, b i = KaehlerDifferential.D R A (c i)) :
    ∃ d : A, p d = 1 ∧ let T := Localization.Away d
      ∃ f : T →ₐ[R] R, (∀ x, f (algebraMap A T x) = p x) ∧
        RingHom.ker f.toRingHom = Ideal.span (Set.range fun i => algebraMap A T (c i)) := by
  let J : Ideal A := Ideal.span (Set.range c)
  let q := Ideal.Quotient.mk J
  let Q := A ⧸ J
  have hJ : J ≤ RingHom.ker p.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hc i
  let f : Q →ₐ[R] R := Ideal.Quotient.liftₐ J p hJ
  have hf (x : A) : f (q x) = p x := rfl
  have hSurj : Function.Surjective f := fun x => ⟨algebraMap R Q x, f.commutes x⟩
  let : FormallyEtale R Q := relativeNodeFormallyEtaleZeroSection_of_basis c b hBasis
  let : Algebra Q R := f.toRingHom.toAlgebra
  let : IsScalarTower R Q R := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let : FormallyEtale Q R := FormallyEtale.of_restrictScalars (R := R)
  let I := RingHom.ker f.toRingHom
  have hId : IsIdempotentElem I := (FormallyEtale.iff_of_surjective hSurj).mp inferInstance
  have hKer : I = (RingHom.ker p.toRingHom).map q := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.mem_map_of_mem q (show p x = 0 from hy)
    · intro hy
      obtain ⟨x, hx, rfl⟩ :=
        Ideal.mem_image_of_mem_map_of_surjective q Ideal.Quotient.mk_surjective hy
      exact hx
  have hIFG : I.FG := hKer.symm ▸ hFG.map q
  obtain ⟨e, he, hI⟩ := (Ideal.isIdempotentElem_iff_of_fg I hIFG).mp hId
  have heI : f e = 0 := by
    change e ∈ I
    rw [hI]
    exact Ideal.subset_span (Set.mem_singleton e)
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (1 - e)
  have hd' : p d = 1 := by
    rw [← hf d, hd, map_sub, map_one, heI, sub_zero]
  let T := Localization.Away d
  have hUnit (s : Submonoid.powers d) : IsUnit (p s) := by
    rcases s with ⟨x, n, rfl⟩
    rw [map_pow, hd', one_pow]
    exact isUnit_one
  obtain ⟨fT, hfT, hKerT⟩ :=
    relativeNodeSectionLocalization_exists (F := T) p (Submonoid.powers d) hUnit
  have hOpen : (RingHom.ker p.toRingHom).map (algebraMap A T) = J.map (algebraMap A T) := by
    apply le_antisymm _ (Ideal.map_mono hJ)
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have hfx : q x ∈ I := show f (q x) = 0 from hx
    rw [hI, Ideal.mem_span_singleton] at hfx
    obtain ⟨z, hz⟩ := hfx
    have hdx : d * x ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (d * x) = 0
      rw [map_mul, hd, hz, ← mul_assoc, sub_mul, one_mul, he.eq, sub_self, zero_mul]
    have hdU : IsUnit (algebraMap A T d) := IsLocalization.Away.algebraMap_isUnit (S := T) d
    change algebraMap A T x ∈ J.map (algebraMap A T)
    apply (Ideal.unit_mul_mem_iff_mem _ hdU).mp
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ hdx
  refine ⟨d, hd', fT, hfT, ?_⟩
  rw [hKerT, hOpen, Ideal.map_span, ← Set.range_comp]
  rfl

/-- The same principal section neighbourhood over a Noetherian ambient. -/
theorem relativeNodeTranslatedSection_idealOnSectionOpen
    {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsNoetherianRing A]
    [FormallySmooth R A]
    (p : A →ₐ[R] R) (c : ι → A) (b : Basis ι A Ω[A⁄R])
    (hc : ∀ i, p (c i) = 0) (hBasis : ∀ i, b i = KaehlerDifferential.D R A (c i)) :
    ∃ d : A, p d = 1 ∧ let T := Localization.Away d
      ∃ f : T →ₐ[R] R, (∀ x, f (algebraMap A T x) = p x) ∧
        RingHom.ker f.toRingHom = Ideal.span (Set.range fun i => algebraMap A T (c i)) :=
  relativeNodeTranslatedSection_idealOnSectionOpen_of_finiteKernel p
    (IsNoetherian.noetherian _) c b hc hBasis

end WP.AlgebraicGeometry
