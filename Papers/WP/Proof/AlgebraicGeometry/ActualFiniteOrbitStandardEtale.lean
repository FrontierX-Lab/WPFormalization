import Papers.WP.Proof.Geometry.ActualFiniteOrbitPolynomialKernel
import Papers.WP.Proof.Geometry.ActualUnitSeparatedPolynomialInterpolation
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Etale.StandardEtale

/-! Local invariant quotients on the open where the orbit is separated by a single coordinate. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry Module Polynomial
open scoped BigOperators

namespace WP.NefFoundations

variable {A B G : Type} [CommRing A] [CommRing B] [Nontrivial B] [Algebra A B]
  [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
  [Algebra.IsInvariant A B G]

omit [SMulCommClass G A B] in
/-- A separating orbit coordinate generates the invariant algebra. -/
theorem orbit_polynomial_eval_surjective [Finite G] (x : B)
    (hSeparates : ∀ g : G, g ≠ 1 → IsUnit (x - g • x)) :
    Function.Surjective (Polynomial.aeval (R := A) x) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  intro b
  obtain ⟨q, hQ, hUnique⟩ := existsUnique_eval_of_unit_differences (fun g : G => g • x)
    (fun g : G => g • b) (fun {_ _} h => pairwise_unit_orbit_sub x hSeparates h)
  have hFixed (g : G) : q.map (MulSemiringAction.toRingHom G B g) = q := by
    let action := MulSemiringAction.toRingHom G B g
    apply hUnique
    refine ⟨degree_map_le.trans_lt hQ.1, fun k => ?_⟩
    let l : G := g⁻¹ * k
    have hGroup : g * l = k := by simp [l, ← mul_assoc]
    have hAction (v : B) : action (l • v) = k • v := by
      change g • (l • v) = k • v
      rw [← mul_smul, hGroup]
    calc
      (q.map action).eval (k • x) = (q.map action).eval (action (l • x)) := by rw [hAction]
      _ = action (q.eval (l • x)) := by rw [Polynomial.eval_map, Polynomial.eval₂_hom]
      _ = action (l • b) := congrArg action (hQ.2 l)
      _ = k • b := hAction b
  have hLifts : q ∈ Polynomial.lifts (algebraMap A B) := by
    apply (Polynomial.lifts_iff_coeff_lifts q).mpr
    intro n
    apply Algebra.IsInvariant.isInvariant (A := A) (B := B) (G := G)
    intro g
    have he := congrArg (fun p : B[X] => p.coeff n) (hFixed g)
    rwa [Polynomial.coeff_map] at he
  obtain ⟨p, hp⟩ := (Polynomial.mem_lifts q).mp hLifts
  refine ⟨p, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp]
  simpa only [one_smul] using hQ.2 (1 : G)

variable [Fintype G]

omit [Nontrivial B] in
private theorem orbit_derivative_isUnit (x : B)
    (hSeparates : ∀ g : G, g ≠ 1 → IsUnit (x - g • x)) :
    IsUnit ((MulSemiringAction.charpoly G x).derivative.eval x) := by
  classical
  let rest : B[X] := ∏ g ∈ (Finset.univ : Finset G).erase 1, (X - C (g • x))
  have hFactor : MulSemiringAction.charpoly G x = (X - C x) * rest := by
    rw [MulSemiringAction.charpoly_eq]
    have hSplit := Finset.mul_prod_erase Finset.univ (fun g : G => (X - C (g • x) : B[X]))
      (Finset.mem_univ (1 : G))
    simpa only [one_smul, rest] using hSplit.symm
  have hRest : IsUnit (rest.eval x) := by
    change IsUnit ((∏ g ∈ (Finset.univ : Finset G).erase 1, (X - C (g • x))).eval x)
    rw [Polynomial.eval_prod]
    refine IsUnit.prod_iff.mpr fun g hg => ?_
    simpa only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using
      hSeparates g (Finset.mem_erase.mp hg).1
  simpa only [hFactor, derivative_mul, derivative_X_sub_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_one, one_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero] using hRest

private theorem unitSeparatedOrbit_adjoinRoot (hInjective : Function.Injective (algebraMap A B))
    (x : B) (hSeparates : ∀ g : G, g ≠ 1 → IsUnit (x - g • x)) :
    ∃ (p : A[X]) (e : AdjoinRoot p ≃ₐ[A] B), p.Monic ∧
      p.map (algebraMap A B) = MulSemiringAction.charpoly G x ∧ e (AdjoinRoot.root p) = x := by
  obtain ⟨p, hZero, hMonic, hPolynomial, hInj⟩ :=
    exists_monic_orbit_adjoinRoot_embedding hInjective x hSeparates
  let lift : AdjoinRoot p →ₐ[A] B := AdjoinRoot.liftAlgHom p (Algebra.ofId A B) x hZero
  have hSurj : Function.Surjective lift := by
    intro b
    obtain ⟨q, hq⟩ := orbit_polynomial_eval_surjective (A := A) x hSeparates b
    exact ⟨AdjoinRoot.mk p q, (AdjoinRoot.liftAlgHom_mk _ _ _ _ q).trans hq⟩
  let e : AdjoinRoot p ≃ₐ[A] B := AlgEquiv.ofBijective lift ⟨hInj, hSurj⟩
  refine ⟨p, e, hMonic, hPolynomial, ?_⟩
  change lift (AdjoinRoot.root p) = x
  exact AdjoinRoot.liftAlgHom_root p (Algebra.ofId A B) x hZero

/-- The separating invariant chart is finite free of rank the size of the acting group. -/
theorem exists_basis_of_unit_separated_orbit (hInjective : Function.Injective (algebraMap A B))
    (x : B) (hSeparates : ∀ g : G, g ≠ 1 → IsUnit (x - g • x)) :
    Nonempty (Basis (Fin (Fintype.card G)) A B) := by
  obtain ⟨p, e, hMonic, hPolynomial, _⟩ := unitSeparatedOrbit_adjoinRoot hInjective x hSeparates
  have hDegree : p.natDegree = Fintype.card G := by
    rw [← hMonic.natDegree_map (algebraMap A B), hPolynomial, MulSemiringAction.charpoly_eq]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun g _ => Polynomial.monic_X_sub_C (g • x))]
    simp
  exact ⟨hDegree ▸ (AdjoinRoot.powerBasisAux' hMonic).map e.toLinearEquiv⟩

omit [Fintype G] in
/-- An invariant algebra with a separating orbit coordinate is a standard étale algebra. -/
theorem isStandardEtale_of_unit_separated_orbit [Finite G]
    (hInjective : Function.Injective (algebraMap A B))
    (x : B) (hSeparates : ∀ g : G, g ≠ 1 → IsUnit (x - g • x)) :
    Algebra.IsStandardEtale A B := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨p, e, hMonic, hPolynomial, hRoot⟩ :=
    unitSeparatedOrbit_adjoinRoot hInjective x hSeparates
  have hDerivative : IsUnit (Polynomial.aeval x p.derivative) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map,
      hPolynomial]
    exact orbit_derivative_isUnit x hSeparates
  have hMapDerivative : IsUnit (e (AdjoinRoot.mk p p.derivative)) := by
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply, hRoot]
    exact hDerivative
  have hUnit : IsUnit (AdjoinRoot.mk p p.derivative) := by
    have hInverse := hMapDerivative.map e.symm.toRingHom
    change IsUnit (e.symm (e (AdjoinRoot.mk p p.derivative))) at hInverse
    rwa [e.symm_apply_apply] at hInverse
  let presentation : StandardEtalePair A := ⟨p, hMonic, p.derivative, 1, 0, 1, by simp⟩
  let eUnit : AdjoinRoot p ≃ₐ[A] Localization.Away (AdjoinRoot.mk p p.derivative) :=
    (IsLocalization.atUnit (AdjoinRoot p) (Localization.Away (AdjoinRoot.mk p p.derivative))
      _ hUnit).restrictScalars A
  exact Algebra.IsStandardEtale.of_equiv
    (presentation.equivAwayAdjoinRoot.trans (eUnit.symm.trans e))

omit [Fintype G] in
/-- The scheme morphism on the separating invariant chart is finite, étale and surjective. -/
theorem separating_orbit_SpecMap_finite_etale_surjective [Finite G]
    (hInjective : Function.Injective (algebraMap A B)) (x : B)
    (hSeparates : ∀ g : G, g ≠ 1 → IsUnit (x - g • x)) :
    let map := Spec.map (CommRingCat.ofHom (algebraMap A B))
    IsFinite map ∧ Etale map ∧ Surjective map := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Algebra.IsStandardEtale A B :=
    isStandardEtale_of_unit_separated_orbit hInjective x hSeparates
  obtain ⟨basis⟩ := exists_basis_of_unit_separated_orbit hInjective x hSeparates
  let _ : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  let _ : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hInjective
  have hFinite : Module.Finite A B := Module.Finite.of_basis basis
  refine ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hFinite), ?_, ⟨?_⟩⟩
  · apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    exact RingHom.etale_algebraMap.mpr inferInstance
  · exact Algebra.IsIntegral.comap_surjective A B

end WP.NefFoundations
