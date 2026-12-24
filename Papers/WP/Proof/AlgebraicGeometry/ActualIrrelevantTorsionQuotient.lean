import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-! Killing the power torsion of the irrelevant ideal in a Noetherian
coordinate ring leaves no element annihilated by that ideal. -/

set_option autoImplicit false

namespace WP.AlgebraicGeometry

variable {R : Type*} [CommRing R]

private def powerAnnihilator (J : Ideal R) (n : ℕ) : Ideal R :=
  (⊥ : Ideal R).colon ((J ^ n : Ideal R) : Set R)

/-- The ideal of power torsion of an ideal, including the homogeneous
irrelevant ideal of a projective coordinate ring. -/
def actualIdealPowerTorsion (J : Ideal R) : Ideal R := ⨆ n, powerAnnihilator J n

private theorem powerAnnihilator_mono (J : Ideal R) : Monotone (powerAnnihilator J) :=
  fun _ _ h => Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right h)

/-- A chart map in which an element of the ideal is invertible kills all
power torsion. The quotient therefore gives the same map on each such chart. -/
theorem actualIdealPowerTorsion_le_ker_of_isUnit {S : Type*} [CommRing S]
    (J : Ideal R) (φ : R →+* S) {f : R} (hf : f ∈ J) (hu : IsUnit (φ f)) :
    actualIdealPowerTorsion J ≤ RingHom.ker φ := by
  refine iSup_le fun n x hx => ?_
  have h := Submodule.mem_colon.mp hx (f ^ n) (Ideal.pow_mem_pow hf n)
  have hZero : x * f ^ n = 0 := by
    simpa only [Submodule.mem_bot, smul_eq_mul] using h
  change φ x = 0
  apply (hu.pow n).mul_left_injective
  change φ x * φ f ^ n = 0 * φ f ^ n
  rw [zero_mul, ← map_pow, ← map_mul, hZero, map_zero]

private theorem exists_actualIdealPowerTorsion_eq_powerAnnihilator [IsNoetherianRing R]
    (J : Ideal R) : ∃ n, actualIdealPowerTorsion J = powerAnnihilator J n := by
  let chain : ℕ →o Submodule R R := ⟨powerAnnihilator J, powerAnnihilator_mono J⟩
  obtain ⟨n, hStable⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance chain
  refine ⟨n, le_antisymm (iSup_le fun m => ?_) (le_iSup (powerAnnihilator J) n)⟩
  rcases le_total m n with hm | hm
  · exact powerAnnihilator_mono J hm
  · exact (hStable m hm).symm.le

/-- The literal localized quotient map is an isomorphism on every chart
inverting a member of the original ideal. -/
noncomputable def actualIdealPowerTorsion_awayEquiv [IsNoetherianRing R]
    (J : Ideal R) {f : R} (hf : f ∈ J) :
    Localization.Away f ≃+*
      Localization.Away (Ideal.Quotient.mk (actualIdealPowerTorsion J) f) := by
  let T := actualIdealPowerTorsion J
  let q := Ideal.Quotient.mk T
  let A := Localization.Away f
  let B := Localization.Away (q f)
  let loc := IsLocalization.Away.map A B q f
  have hInjective : Function.Injective loc := by
    apply (IsLocalization.Away.map_injective_iff (S := A) (Q := B) q f).mpr
    intro a ha
    have hMem : a ∈ actualIdealPowerTorsion J := Ideal.Quotient.eq_zero_iff_mem.mp ha
    obtain ⟨n, hStable⟩ := exists_actualIdealPowerTorsion_eq_powerAnnihilator J
    rw [hStable] at hMem
    have h := Submodule.mem_colon.mp hMem (f ^ n) (Ideal.pow_mem_pow hf n)
    exact ⟨n, by simpa only [Submodule.mem_bot, smul_eq_mul, mul_comm a (f ^ n)] using h⟩
  have hSurjective : Function.Surjective loc := by
    apply (IsLocalization.Away.map_surjective_iff (S := A) (Q := B) q f).mpr
    intro a
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := T) a
    exact ⟨b, 0, by simpa only [pow_zero, one_mul] using hb⟩
  exact RingEquiv.ofBijective loc ⟨hInjective, hSurjective⟩

/-- The actual quotient by power torsion is torsion-free for annihilation
by the image of the original ideal. -/
theorem actualIdealPowerTorsion_quotient_noAnnihilator [IsNoetherianRing R]
    (J : Ideal R) (x : R ⧸ actualIdealPowerTorsion J)
    (hx : ∀ a ∈ J.map (Ideal.Quotient.mk (actualIdealPowerTorsion J)), a * x = 0) :
    x = 0 := by
  let T := actualIdealPowerTorsion J
  let q := Ideal.Quotient.mk T
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := T) x
  change q y = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  obtain ⟨n, hStable⟩ := exists_actualIdealPowerTorsion_eq_powerAnnihilator J
  have hMul : J ^ n * J ≤ (⊥ : Ideal R).colon {y} := by
    rw [Ideal.mul_le]
    intro b hb a ha
    have haT : a * y ∈ T := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_mul]
      exact hx (q a) (Ideal.mem_map_of_mem q ha))
    change a * y ∈ actualIdealPowerTorsion J at haT
    rw [hStable] at haT
    have hbT := Submodule.mem_colon.mp haT b hb
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    rw [Submodule.mem_bot] at hbT
    change (b * a) * y = 0
    change (a * y) * b = 0 at hbT
    calc
      (b * a) * y = (a * y) * b := by ac_rfl
      _ = 0 := hbT
  apply le_iSup (powerAnnihilator J) (n + 1)
  apply Submodule.mem_colon.mpr
  intro a ha
  rw [pow_succ] at ha
  have h := Submodule.mem_colon_singleton.mp (hMul ha)
  simpa only [smul_eq_mul, mul_comm a y] using h

set_option maxHeartbeats 1500000 in
-- The proof reduces the annihilator condition in each homogeneous summand of the ideal power.
/-- Power torsion of a homogeneous ideal is homogeneous for the original
grading, so its quotient retains the original projective chart grading. -/
theorem actualIdealPowerTorsion_isHomogeneous {σ : Type*} [SetLike σ R]
    [AddSubmonoidClass σ R] (𝒜 : ℕ → σ) [GradedRing 𝒜] (J : Ideal R)
    (hJ : J.IsHomogeneous 𝒜) : (actualIdealPowerTorsion J).IsHomogeneous 𝒜 := by
  classical
  have hPower (n : ℕ) : (J ^ n).IsHomogeneous 𝒜 := by
    induction n with
    | zero => simpa only [pow_zero, Ideal.one_eq_top] using Ideal.IsHomogeneous.top 𝒜
    | succ n ih =>
      rw [pow_succ]
      exact ih.mul hJ
  change (⨆ n, powerAnnihilator J n).IsHomogeneous 𝒜
  refine Ideal.IsHomogeneous.iSup (𝒜 := 𝒜) (f := powerAnnihilator J) ?_
  intro n d x hx
  apply Submodule.mem_colon.mpr
  intro a ha
  simp only [Submodule.mem_bot, smul_eq_mul]
  rw [← DirectSum.sum_support_decompose 𝒜 a, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro e _
  let b := DirectSum.decompose 𝒜 a e
  have hb : (b : R) ∈ J ^ n :=
    (Ideal.IsHomogeneous.mem_iff 𝒜 (hPower n)).mp ha e
  have h := Submodule.mem_colon.mp hx (b : R) hb
  have hZero : x * (b : R) = 0 := by
    simpa only [Submodule.mem_bot, smul_eq_mul] using h
  rw [← DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 b.property, hZero]
  simp

end WP.AlgebraicGeometry
