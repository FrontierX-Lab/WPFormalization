import Papers.WP.Proof.AlgebraicGeometry.ActualFirstOrderSmoothingRelation
import Papers.WP.Proof.AlgebraicGeometry.ActualFirstOrderSmoothingDescent

/-! The kernel of a functional cuts out the flat lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct Module
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing


variable {A B P : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [CommRing B] [Algebra A B] [CommRing P] [Algebra A P]
    (x : A) (hm : x ∈ IsLocalRing.maximalIdeal A)
    (hk : ∀ a ∈ IsLocalRing.maximalIdeal A, a * x = 0)

local notation "R" => A ⧸ Ideal.span (singleton x : Set A)
local notation "m" => IsLocalRing.maximalIdeal A
local notation "S" => B ⧸ Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)
include hm hk in
theorem lift_relation [Algebra R B] [IsScalarTower A R B] [Module.Flat R B]
    [Algebra.FiniteType A P] (p : P →ₐ[A] B) (hp : Function.Surjective p)
    (hx : algebraMap A P x ∈ RingHom.ker p)
    (d : letI := p.toRingHom.toAlgebra; ↥(RingHom.ker p) →ₗ[P] B)
    (hd : d ⟨algebraMap A P x, hx⟩ = 1) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C) (_ : Module.Flat A C)
      (_ : Algebra.FiniteType A C) (g : C →ₐ[A] B) (v : P →ₐ[A] C),
        Function.Surjective g ∧ (∀ u, g u = 0 ↔ u ∈ (Ideal.span ({x} : Set A)).map (algebraMap A C))
          ∧ (∀ a, g (v a) = p a) ∧
          ∀ z : RingHom.ker p, ∃ c : C, g c = d z ∧ x • c = v z := by
  let _ := p.toRingHom.toAlgebra
  let J := RingHom.ker p
  let K : Ideal P := (LinearMap.ker d).map J.subtype
  have hK (z : P) : z ∈ K ↔ ∃ h : z ∈ J, d ⟨z, h⟩ = 0 := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.property, ha⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨z, h⟩, h', rfl⟩
  let g := Ideal.Quotient.liftₐ K p (fun z hz => ((hK z).mp hz).choose)
  have hg : Function.Surjective g := fun b => by
    obtain ⟨a, rfl⟩ := hp b
    exact ⟨Ideal.Quotient.mk K a, rfl⟩
  have coeff (z : J) : ∃ c : P ⧸ K, g c = d z ∧ x • c = Ideal.Quotient.mk K z := by
    let e : J := ⟨algebraMap A P x, hx⟩
    obtain ⟨t, ht⟩ := hp (d z)
    refine ⟨Ideal.Quotient.mk K t, ht, ?_⟩
    rw [Algebra.smul_def]
    change Ideal.Quotient.mk K (algebraMap A P x) * _ = _
    rw [← map_mul, mul_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    apply (hK _).mpr
    refine ⟨(t • e - z).property, ?_⟩
    change d (t • e - z) = 0
    rw [map_sub, map_smul, show d e = 1 from hd, Algebra.smul_def, mul_one, sub_eq_zero]
    exact ht
  have kernel (u : P ⧸ K) : g u = 0 ↔ ∃ v, x • v = u := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    change p a = 0 ↔ _
    constructor
    · intro ha
      obtain ⟨c,_,hc⟩ := coeff ⟨a,ha⟩
      exact ⟨c,hc⟩
    · rintro ⟨v, hv⟩
      change g (Ideal.Quotient.mk K a) = 0
      rw [← hv, Algebra.smul_def, map_mul, g.commutes]
      have hz : algebraMap A B x = 0 := (p.commutes x).symm.trans hx
      rw [hz, zero_mul]
  have ann (u : P ⧸ K) (hu : x • u = 0) : g u ∈ m • (⊤ : Submodule A B) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [Algebra.smul_def] at hu
    change Ideal.Quotient.mk K (algebraMap A P x) * _ = 0 at hu
    rw [← map_mul, mul_comm, Ideal.Quotient.eq_zero_iff_mem, hK] at hu
    obtain ⟨_, he⟩ := hu
    change d (a • (⟨algebraMap A P x, hx⟩ : J)) = 0 at he
    rw [map_smul, hd, Algebra.smul_def, mul_one] at he
    change p a ∈ _
    rw [show p a = 0 from he]
    exact zero_mem _
  let _ : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr
    ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)).trans_lt
      (IsLocalRing.maximalIdeal.isMaximal A).lt_top).ne
  let _ : IsLocalRing R := IsLocalRing.of_surjective' (Ideal.Quotient.mk _)
    Ideal.Quotient.mk_surjective
  let _ : Module.Free R B := free
  refine ⟨P ⧸ K, inferInstance, inferInstance, flat_criterion x hm hk g.toLinearMap hg
    (fun u => (kernel u).mp) ann, inferInstance, g, Ideal.Quotient.mkₐ A K, hg, ?_, fun _ => rfl,
    coeff⟩
  intro u
  rw [kernel, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  simp only [Algebra.smul_def, dvd_def]
  exact exists_congr fun _ => eq_comm

end WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing
