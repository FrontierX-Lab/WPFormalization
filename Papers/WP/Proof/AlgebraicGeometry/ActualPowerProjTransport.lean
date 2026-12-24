import Papers.WP.Proof.AlgebraicGeometry.ActualPowerChartGlue
import Papers.WP.Proof.AlgebraicGeometry.ActualPowerChartSpecialization
import Papers.WP.Proof.AlgebraicGeometry.ActualPowerStandardDenominator
import Papers.WP.Proof.AlgebraicGeometry.ActualPowerChartFromRelations
import Papers.WP.Proof.AlgebraicGeometry.ActualPowerCoverRelations
import Papers.WP.Proof.AlgebraicGeometry.ActualPowerTransportIdentities

/-! Reconstruction of a map on projective spectra from two components
of a family of tests. The auxiliary degree is fixed before the tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A T B I L : Type} [CommRing R] [CommRing A] [Algebra R A]
    {G : ℕ → Submodule R A} [GradedAlgebra G] {d m : ℕ}

private abbrev sc (G : ℕ → Submodule R A) [GradedAlgebra G] (s : A) :=
  (fromZeroRingHom G (Submonoid.powers s)).comp (algebraMap R (G 0))

local instance powerProjTransportChartAlgebra (s : A) : Algebra R (Away G s) := (sc G s).toAlgebra

section Single

variable [CommRing T] [Algebra R T] [CommRing B] [Algebra T B] [Algebra R B]
    [IsScalarTower R T B] {H : ℕ → Submodule T B} [GradedAlgebra H]

private theorem chartOfTest (s : G d)
    (hgen : Function.Surjective (aeval (R := R) (actualPowerRatio s.property)))
    (v : G d → H d) (w : G (m • d) → H (m • d)) (h : actualPowerTestsDetect v w) :
    ∃ f : Away G s.val →+* Away H (v s).val,
      f.comp (sc G s.val) = (sc H (v s).val).comp (algebraMap R T) ∧
      ∀ x, f (actualPowerRatio s.property x) = actualPowerRatio (v s).property (v x) := by
  let x (a : G d) : G (1 • d) := ⟨a.val, by rw [one_smul]; exact a.property⟩
  let y (a : G d) : H (1 • d) := ⟨(v a).val, by rw [one_smul]; exact (v a).property⟩
  have hx : aeval (fun i => (x i).val) (X s : MvPolynomial (G d) R) = s.val ^ 1 := by
    rw [aeval_X, pow_one]
  have hy : aeval (fun i => (y i).val) (X s : MvPolynomial (G d) R) = (v s).val ^ 1 := by
    rw [aeval_X, pow_one]
  let : Algebra R (Away H (v s).val) := ((sc H (v s).val).comp (algebraMap R T)).toAlgebra
  obtain ⟨f, hf, _⟩ := existsUnique_actualPowerChartFromRelations G H s.property (v s).property
    1 1 Nat.one_pos x y (X s) (isHomogeneous_X R s) hx hy
    (actualPowerTestsDetect_homogeneous v w h) hgen
  exact ⟨f.toRingHom, RingHom.ext (fun r => f.commutes r), hf⟩

end Single

set_option maxHeartbeats 1200000 in
-- All choices of exponents precede the choice of the coefficient algebra T.
/-- If tests detect zero on the target components, then the two
observed degrees suffice to construct a map over the given base.
Its chart formula gives specialization to all compatible tests. -/
theorem exists_actualPowerProjTransport [Finite I] [Finite L] (hd : 0 < d)
    (s : I → G d) (u : L → G d)
    (hs : ∀ x : Proj G, ∃ i, x ∈ Proj.basicOpen G (s i).val)
    (hgen : ∀ i, Function.Surjective (aeval (R := R) (actualPowerRatio (s i).property))) :
    ∃ k : ℕ, ∀ m, k ≤ m →
      ∀ {T B : Type} [CommRing T] [Algebra R T] [CommRing B] [Algebra T B] [Algebra R B]
        [IsScalarTower R T B] {H : ℕ → Submodule T B} [GradedAlgebra H]
        (v : G d → H d) (w : G (m • d) → H (m • d)), actualPowerTestsDetect v w →
        (∀ y : Proj H, ∃ j, y ∈ Proj.basicOpen H (v (u j)).val) →
        ∃ p : Proj H ⟶ Proj G, p ≫ gradedProjToCoefficients G =
          gradedProjToCoefficients H ≫ Spec.algebraMap R T ∧
          actualPowerChartFormula hd (algebraMap R T) s v p := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨k, hk⟩ := exists_actualPowerCoverRelations hd (fun i => (s i).property)
    (fun j => (u j).property) hs
  refine ⟨k, ?_⟩
  intro m hm T B _ _ _ _ _ _ H _ v w h hu
  have hc : ∀ y : Proj H, ∃ i, y ∈ Proj.basicOpen H (v (s i)).val := by
    refine actualPowerCover_of_relations hu m ?_
    intro j
    obtain ⟨a, ha⟩ := hk m hm j
    exact ⟨fun i => (w (a i)).val, actualPowerTestsDetect_cover v w h s (u j) a ha⟩
  choose f hf he using fun i => chartOfTest (s i) (hgen i) v w h
  obtain ⟨p, hp⟩ := exists_actualPowerChartGlue hd (algebraMap R T) v s hc
    (fun i => actualPowerRatioGenerates_of_surjective (s i).property (hgen i)) f hf he
  have hform : actualPowerChartFormula hd (algebraMap R T) s v p :=
    fun i => ⟨f i, hf i, he i, hp i⟩
  exact ⟨p, actualPowerChartFormula_over hform hc, hform⟩

end WP.AlgebraicGeometry.MarkedCurves
