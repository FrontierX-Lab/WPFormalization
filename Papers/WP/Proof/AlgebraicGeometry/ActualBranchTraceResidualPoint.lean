import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTracePrincipalGeometry

/-! The origin of the residual affine line and the same point over a local base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Polynomial IsLocalRing
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {V k : Type} [CommRing V] [Field k]

abbrev centre (k : Type) [Field k] : Ideal k[X] := RingHom.ker constantCoeff

abbrev above (f : V →+* k) : Ideal V[X] := (centre k).comap (mapRingHom f)

instance centre_prime : (centre k).IsPrime := RingHom.ker_isPrime _

instance above_prime (f : V →+* k) : (above f).IsPrime :=
  Ideal.comap_isPrime (mapRingHom f) _

theorem mem_above (f : V →+* k) (p : V[X]) :
    p ∈ above f ↔ f (p.eval 0) = 0 := by
  change (p.map f).coeff 0 = 0 ↔ _
  rw [coeff_map,coeff_zero_eq_eval_zero]

theorem above_map (f : V →+* k) (hf : Surjective f) :
    (above f).primeCompl.map (mapRingHom f) = (centre k).primeCompl := by
  ext p
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ha
  intro h
  obtain ⟨a,rfl⟩ := map_surjective f hf p
  exact ⟨a,h,rfl⟩

theorem above_lift (f : V →+* k) (hf : Surjective f)
    {R S : Type} [CommRing R] [CommRing S] [Algebra V[X] R] [Algebra k[X] S]
    [IsLocalization.AtPrime R (above f)] [IsLocalization.AtPrime S (centre k)] :
    ∃ j : R →+* S, Surjective j ∧
      ∀ p : V[X], j (algebraMap V[X] R p) = algebraMap k[X] S (p.map f) := by
  let M := (above f).primeCompl
  let _ : IsLocalization (M.map (mapRingHom f)) S := by
    unfold M
    rw [above_map f hf]
    exact inferInstanceAs (IsLocalization.AtPrime S (centre k))
  let j : R →+* S := IsLocalization.map S (mapRingHom f) (Submonoid.le_comap_map M)
  exact ⟨j,IsLocalization.map_surjective_of_surjective M R (g := mapRingHom f) S
    (map_surjective f hf), fun p => IsLocalization.map_eq (Submonoid.le_comap_map M) p⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
