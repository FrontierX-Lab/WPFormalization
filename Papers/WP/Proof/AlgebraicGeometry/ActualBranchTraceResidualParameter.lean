import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceResidualPoint

/-! The residue map and uniformizer of the local ring of the residual line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Polynomial IsLocalRing
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {V k : Type} [CommRing V] [Field k]

variable {S : Type} [CommRing S] [Algebra k[X] S] [IsLocalization.AtPrime S (centre k)]

include k in
theorem centre_val [IsDomain S] : ValuationRing S := by
  let _ := IsLocalization.AtPrime.isLocalRing S (centre k)
  let _ : IsPrincipalIdealRing S := IntegralCover.principal_line_ring (centre k).primeCompl
  infer_instance

theorem centre_inj : Injective (algebraMap k[X] S) := by
  apply IsLocalization.injective S (M := (centre k).primeCompl)
  intro p hp
  rw [mem_nonZeroDivisors_iff_ne_zero]
  rintro rfl
  exact hp (Ideal.zero_mem _)

theorem centre_parameter [Algebra k S] [IsScalarTower k k[X] S] :
    algebraMap k[X] S X ≠ 0 ∧
    ∃ ρ : S →ₐ[k] k, (∀ p : k[X], ρ (algebraMap k[X] S p) = p.eval 0) ∧
      ∀ r, ρ r = 0 ↔ ∃ y, algebraMap k[X] S X * y = r := by
  have hu (a : (centre k).primeCompl) : IsUnit (constantCoeff a.val) :=
    isUnit_iff_ne_zero.mpr a.property
  let f : S →+* k := IsLocalization.lift hu
  have hf (p : k[X]) : f (algebraMap k[X] S p) = p.coeff 0 := IsLocalization.lift_eq hu p
  let ρ : S →ₐ[k] k := { f with
    commutes' := fun a => by
      change f (algebraMap k S a) = a
      rw [IsScalarTower.algebraMap_apply k k[X] S,hf]
      exact coeff_C_zero }
  refine ⟨fun e => X_ne_zero (centre_inj (e.trans (map_zero _).symm)),ρ,
    fun p => (hf p).trans (coeff_zero_eq_eval_zero p),?_⟩
  intro r
  constructor
  · intro hr
    obtain ⟨⟨p,a⟩,he⟩ := IsLocalization.surj (centre k).primeCompl r
    change r * algebraMap k[X] S a.val = algebraMap k[X] S p at he
    have hp : p.coeff 0 = 0 := by
      rw [← hf,← he,map_mul,show f r = 0 from hr,zero_mul]
    obtain ⟨q,rfl⟩ := X_dvd_iff.mpr hp
    obtain ⟨u,hu⟩ := IsLocalization.map_units S a
    refine ⟨algebraMap k[X] S q * ↑u⁻¹,?_⟩
    rw [← mul_assoc,← map_mul,← he,← hu,mul_assoc,Units.mul_inv,mul_one]
  · rintro ⟨y,rfl⟩
    change f _ = 0
    rw [map_mul,hf,coeff_X_zero,zero_mul]

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
