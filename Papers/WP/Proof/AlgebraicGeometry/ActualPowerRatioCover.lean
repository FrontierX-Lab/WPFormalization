import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteDegreeProjDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualPowerStandardDenominator

/-! Simultaneous generator charts at every sufficiently large factorial degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry HomogeneousLocalization MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (G : ℕ → Submodule R A) [GradedAlgebra G]

local instance ratioCoverAlgebra (s : A) : Algebra R (Away G s) :=
  ((fromZeroRingHom G _).comp (algebraMap R (G 0))).toAlgebra

private theorem normalize {k d N : ℕ} {s : A} (hs : s ∈ G d)
    (hk : 0 < k) (he : k • d = N)
    (hgen : Function.Surjective (aeval (R := R) (fun x : G (k • d) =>
      Away.mk G hs k x.val x.property))) :
    ∃ t : G N, t.val = s ^ k ∧
      Function.Surjective (aeval (R := R) (actualPowerRatio t.property)) := by
  subst N
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact ⟨⟨_, SetLike.pow_mem_graded _ hs⟩, rfl, actualPowerRatio_surjective_of_power hs l hgen⟩

/-- Choose the denominators in the degree of the linear system itself.
The cutoff is fixed before specifying the second scheme. -/
theorem exists_actualPowerRatioCover [CompactSpace (Proj G)]
    [LocallyOfFiniteType (gradedProjToCoefficients G)] :
    ∃ N : ℕ, ∀ D, N ≤ D → ∃ (I : Type) (_ : Fintype I) (s : I → G D.factorial),
      (∀ x : Proj G, ∃ i, x ∈ Proj.basicOpen G (s i).val) ∧
      ∀ i, Function.Surjective (aeval (R := R) (actualPowerRatio (s i).property)) := by
  classical
  obtain ⟨N, _, hN, _⟩ := exists_actualGradedChartMorphism_singleDegree G 0
  refine ⟨N, ?_⟩
  intro D hD
  obtain ⟨I, hI, d, k, s, hs, _, hk, he, hc, _, hgen⟩ := hN D hD
  choose t ht hg using fun i => normalize G (hs i) (hk i) (he i) (hgen i)
  refine ⟨I, Fintype.ofFinite I, t, ?_, hg⟩
  intro x
  obtain ⟨i, hi⟩ := hc x
  refine ⟨i, ?_⟩
  rwa [ht, Proj.basicOpen_pow _ _ _ (hk i)]

end WP.AlgebraicGeometry.MarkedCurves
