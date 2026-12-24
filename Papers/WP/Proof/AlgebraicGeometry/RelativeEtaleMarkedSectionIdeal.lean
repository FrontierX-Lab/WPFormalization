import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeSectionIdempotentOpen
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeAmbientFibreAlgebraMap

/-! A marked étale chart may be shrunk around the whole section so its
marked ideal is the genuine pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra

namespace WP.AlgebraicGeometry

set_option maxHeartbeats 600000 in
-- The actual local chart expressions retain their full scheme and module data.
private theorem sectionIdeal_onPrincipalOpen_of_formallyEtaleQuotient
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (p : A →ₐ[R] R) (J : Ideal A) (hJ : J ≤ RingHom.ker p.toRingHom)
    (hp : (RingHom.ker p.toRingHom).FG)
    [FormallyEtale R (A ⧸ J)] :
    ∃ d : A, p d = 1 ∧ let T := Localization.Away d
      ∃ p' : T →ₐ[R] R, (∀ a, p' (algebraMap A T a) = p a) ∧
        RingHom.ker p'.toRingHom = J.map (algebraMap A T) := by
  let Q := A ⧸ J
  let q := Ideal.Quotient.mk J
  let f : Q →ₐ[R] R := Ideal.Quotient.liftₐ J p hJ
  have hSurj : Function.Surjective f := fun x => ⟨algebraMap R Q x, f.commutes x⟩
  let : Algebra Q R := f.toRingHom.toAlgebra
  let : IsScalarTower R Q R := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let : FormallyEtale Q R := FormallyEtale.of_restrictScalars (R := R)
  let I := RingHom.ker f.toRingHom
  have hId : IsIdempotentElem I := (FormallyEtale.iff_of_surjective hSurj).mp inferInstance
  have hKer : (RingHom.ker p.toRingHom).map q = I := by
    change (Ideal.comap q (RingHom.ker f.toRingHom)).map q = I
    exact Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective I
  have hFG : I.FG := hKer ▸ hp.map q
  obtain ⟨e, he, hI⟩ := (Ideal.isIdempotentElem_iff_of_fg I hFG).mp hId
  have heI : f e = 0 := by
    change e ∈ I
    rw [hI]
    exact Ideal.subset_span (Set.mem_singleton e)
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (1 - e)
  have hd' : p d = 1 := by
    change f (q d) = 1
    rw [hd, map_sub, map_one, heI, sub_zero]
  let T := Localization.Away d
  have hUnit (s : Submonoid.powers d) : IsUnit (p s) := by
    rcases s with ⟨x, n, rfl⟩
    rw [map_pow, hd', one_pow]
    exact isUnit_one
  obtain ⟨p', hp', hKer⟩ :=
    relativeNodeSectionLocalization_exists (F := T) p (Submonoid.powers d) hUnit
  refine ⟨d, hd', p', hp', hKer.trans (le_antisymm ?_ (Ideal.map_mono hJ))⟩
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  have hfx : q x ∈ I := hx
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

set_option maxHeartbeats 600000 in
-- The actual local chart expressions retain their full scheme and module data.
/-- The actual marking ideal of a section through an étale chart is the pullback of the
original marked ideal after shrinking to an affine neighbourhood containing the entire section. -/
theorem relativeEtaleMarkedSectionIdeal_onPrincipalOpen_of_fg
    {R A S : Type} [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    (p : A →ₐ[R] R) (q : S →ₐ[R] R) (j : A →ₐ[R] S)
    (hj : j.toRingHom.FormallyEtale) (hMark : q.comp j = p) (hq : (RingHom.ker q.toRingHom).FG) :
    ∃ d : S, q d = 1 ∧ let T := Localization.Away d
      ∃ q' : T →ₐ[R] R, (∀ s, q' (algebraMap S T s) = q s) ∧
        RingHom.ker q'.toRingHom =
          (RingHom.ker p.toRingHom).map ((algebraMap S T).comp j.toRingHom) := by
  let I := RingHom.ker p.toRingHom
  let J := I.map j.toRingHom
  have hJ : J ≤ RingHom.ker q.toRingHom := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    change RingHom.ker p.toRingHom ≤ RingHom.ker (q.comp j).toRingHom
    rw [hMark]
  let : Algebra A S := j.toRingHom.toAlgebra
  let : FormallyEtale A S := hj
  let : Algebra (A ⧸ I) (S ⧸ J) := Ideal.Quotient.algebraQuotientMapQuotient (p := I)
  let : FormallyEtale (A ⧸ I) (S ⧸ J) := relativeNodeFormallyEtaleQuotientMap (A := S) I
  let : IsScalarTower R (A ⧸ I) (S ⧸ J) :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := A ⧸ I) (A := S ⧸ J) fun r => by
      change Ideal.Quotient.mk J (algebraMap R S r) = Ideal.Quotient.mk J (j (algebraMap R A r))
      rw [j.commutes]
  let e := Ideal.quotientKerAlgEquivOfSurjective
    (f := p) (show Function.Surjective p from fun r => ⟨algebraMap R A r, p.commutes r⟩)
  let : FormallyEtale R (A ⧸ I) := FormallyEtale.of_equiv e.symm
  let : FormallyEtale R (S ⧸ J) := FormallyEtale.comp R (A ⧸ I) (S ⧸ J)
  obtain ⟨d, hd, q', hq', hKer⟩ := sectionIdeal_onPrincipalOpen_of_formallyEtaleQuotient q J hJ hq
  exact ⟨d, hd, q', hq', hKer.trans (Ideal.map_map _ _)⟩


/-- The Noetherian affine form follows from finite generation of the actual marking ideal. -/
theorem relativeEtaleMarkedSectionIdeal_onPrincipalOpen
    {R A S : Type} [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    [IsNoetherianRing S]
    (p : A →ₐ[R] R) (q : S →ₐ[R] R) (j : A →ₐ[R] S)
    (hj : j.toRingHom.FormallyEtale) (hMark : q.comp j = p) :
    ∃ d : S, q d = 1 ∧ let T := Localization.Away d
      ∃ q' : T →ₐ[R] R, (∀ s, q' (algebraMap S T s) = q s) ∧
        RingHom.ker q'.toRingHom =
          (RingHom.ker p.toRingHom).map ((algebraMap S T).comp j.toRingHom) :=
  relativeEtaleMarkedSectionIdeal_onPrincipalOpen_of_fg p q j hj hMark
    (IsNoetherian.noetherian _)

end WP.AlgebraicGeometry
