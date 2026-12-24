import Papers.WP.Proof.AlgebraicGeometry.ActualSocleLocalFunctional
import Papers.WP.Proof.AlgebraicGeometry.ActualSocleFlatQuotientChart
import Papers.WP.Proof.AlgebraicGeometry.ActualSocleFlatDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualSocleLiftByRelations

/-! Local flat lifts yield a simultaneous functional on global polynomial relations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct Module
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift

variable {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B]
    (x : A)

local notation "R" => A ⧸ Ideal.span (singleton x : Set A)
local notation "m" => IsLocalRing.maximalIdeal A
local notation "S" => B ⧸ Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)

def LocalLifts (B : Type) [CommRing B] [Algebra A B] : Prop :=
  ∀ n : Ideal B, n.IsPrime →
    ∃ (D E : Type) (_ : CommRing D) (_ : CommRing E) (_ : Algebra A D) (_ : Module.Flat A D)
      (j : B →+* E) (r : D →+* E) (q : Ideal E),
      j.Flat ∧ Function.Surjective r ∧ q ≠ ⊤ ∧ n ≤ q.comap j ∧
      (∀ a, r (algebraMap A D a) = j (algebraMap A B a)) ∧
      ∀ d, r d = 0 ↔ d ∈ (Ideal.span ({x} : Set A)).map (algebraMap A D)

theorem global_functional [IsArtinianRing A] [Algebra.FiniteType A B]
    (hx : x ≠ 0) (hk : ∀ a ∈ m, a * x = 0) (h : LocalLifts x B)
    {ι : Type} [Finite ι] (p : MvPolynomial ι A →ₐ[A] B)
    (hJ : algebraMap A (MvPolynomial ι A) x ∈ RingHom.ker p) :
    letI := p.toRingHom.toAlgebra
    ∃ d : ↥(RingHom.ker p) →ₗ[MvPolynomial ι A] S,
      d ⟨algebraMap A (MvPolynomial ι A) x, hJ⟩ = 1 := by
  let P := MvPolynomial ι A
  let _ := p.toRingHom.toAlgebra
  let _ : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let _ : Module.Finite P ↥(RingHom.ker p) := .of_fg (IsNoetherian.noetherian _)
  let N := (IsLocalRing.maximalIdeal A).map (algebraMap A B)
  apply descend
  intro n hn
  let _ : n.IsMaximal := hn
  obtain ⟨D, E, _, _, _, _, j, r, q, hj, hr, hq, hqn, hc, he⟩ :=
    h (n.comap (Ideal.Quotient.mk N)) (Ideal.comap_isPrime _ _)
  obtain ⟨t, ht, ht', Q, hQ, hQn⟩ := reduction_chart N j hj n q hq hqn
  let T := E ⧸ N.map j
  let _ : Algebra S T := t.toAlgebra
  let _ : Algebra P T := Algebra.compHom T (algebraMap P S)
  let _ : IsScalarTower P S T := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Module.Flat S T := RingHom.flat_algebraMap_iff.mp ht
  choose v hv using fun i => hr (j (p (MvPolynomial.X i)))
  let l : P →ₐ[A] D := MvPolynomial.aeval v
  have hw : r.comp l.toRingHom = j.comp p.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change r (l (algebraMap A P a)) = j (p (algebraMap A P a))
      rw [l.commutes, p.commutes, hc]
    · intro i
      change r (MvPolynomial.aeval v (MvPolynomial.X i)) = j (p _)
      rw [MvPolynomial.aeval_X, hv]
  have hw' (a : P) : r (l a) = j (p a) := DFunLike.congr_fun hw a
  let f := (Ideal.Quotient.mk (N.map j)).comp r
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Q, hQ, hQn, ?_⟩
  apply local_functional x hx hk _ hJ l f
  · intro a ha
    rw [RingHom.comp_apply, hc]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem j
      (Ideal.mem_map_of_mem _ ha))
  · intro a
    rw [RingHom.comp_apply, hw']
    exact (ht' (p a)).symm
  · intro a ha
    rw [← he, hw', RingHom.mem_ker.mp ha, map_zero]

end WP.AlgebraicGeometry.MarkedCurves.SocleLift
