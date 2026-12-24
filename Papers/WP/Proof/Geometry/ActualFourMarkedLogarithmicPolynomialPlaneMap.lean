import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicPolynomialReadout
import Batteries.Tactic.OpenPrivate

/-! The original affine conic chart reads the true logarithmic projective
morphism wherever the specified logarithmic coordinate is a unit. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial
open HomogeneousLocalization
open WP.AlgebraicGeometry WP.Geometry.OriginalMarkedCartier WP.Geometry.ProjectiveNodeComponents
open scoped TensorProduct WP.Geometry.ProjectiveSmoothing

namespace WP.AlgebraicGeometry

section MixedCoefficients

variable {K S A D σ : Type} [CommRing K] [CommRing S] [CommRing A] [CommRing D] [Algebra S A]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Read a projective coordinate probe after a substitution whose source and
target gradings are defined over different coefficient rings. -/
theorem homogeneousCoordinateProbe_graded_map_alongAlgebras
    (G : ℕ → Submodule S A) [GradedRing G] (ψ : A →+* D) (φ : K →+* D)
    (f : MvPolynomial.homogeneousSubmodule σ K →+*ᵍ G)
    (hf : HomogeneousIdeal.irrelevant G ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ K)).map f)
    (hφ : ∀ k, ψ (f (MvPolynomial.C k)) = φ k)
    (i : σ) (hi : IsUnit (ψ (f (MvPolynomial.X i)))) :
    homogeneousCoordinateProbe G ψ (f (MvPolynomial.X i))
        (f.map_mem (MvPolynomial.isHomogeneous_X K i)) Nat.zero_lt_one hi ≫ Proj.map f hf =
      projectiveCoordinateProbe φ (fun j => ψ (f (MvPolynomial.X j))) i hi := by
  have hd : (MvPolynomial.X i : MvPolynomial σ K) ∈ MvPolynomial.homogeneousSubmodule σ K 1 :=
    MvPolynomial.isHomogeneous_X K i
  rw [homogeneousCoordinateProbe, projectiveCoordinateProbe, Category.assoc,
    Proj.awayι_comp_map f hf Nat.zero_lt_one (MvPolynomial.X i) hd,
    ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  let x (j : σ) := ψ (f (MvPolynomial.X j))
  have hpol : MvPolynomial.eval₂Hom φ x = ψ.comp f.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro k
      exact (MvPolynomial.eval₂Hom_C _ _ _).trans (hφ k).symm
    · intro j
      exact MvPolynomial.eval₂Hom_X' _ _ _
  ext a : 1
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ hd a
  rw [RingHom.comp_apply, Away.map_mk]
  apply (homogeneousCoordinateRingHom_mk_iff _ G _ hi
    (f.map_mem hd) n (f p) (f.map_mem hp) _).mpr
  simpa only [hpol, RingHom.comp_apply, GradedRingHom.coe_toRingHom] using
    (projectiveCoordinateRingHom_mk_iff φ x i hi n p hp _).mp rfl

end MixedCoefficients

end WP.AlgebraicGeometry

namespace WP.Geometry.GlobalConormal

open private markedProjLogGradedMap_relevant in actualMarkedLogarithmicPlaneMap

variable (K : Type) [Field K] {D : Type} [CommRing D]

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev B := ProjectiveSmoothing.Base K
private abbrev S := markedBaseRing K
private abbrev G (d : ℕ) := ((ProjectiveSmoothing.grading K) d).baseChange (S K)
private abbrev f : ProjectiveSmoothing.grading K →+*ᵍ G K :=
  gradedProjScalarMap (S := S K) (ProjectiveSmoothing.grading K)
private abbrev v (b : Bool) := ProjectiveSmoothing.variableClass K (activeIndex b)

set_option maxHeartbeats 800000 in
-- Compare the actual scheme maps through both graded localizations at the chosen opens.
/-- The actual normalized affine chart probe reads the three specified
logarithmic coordinates of the true projective morphism. -/
theorem actualMarkedLogarithmicPolynomialChart_map
    (θ : S K →+* D) (b : Bool) (u : D) (k : Fin 3)
    (h : IsUnit (originalMarkedPolynomialEvaluation K θ b u (markedProjLogCoordinate K k))) :
    Spec.map (CommRingCat.ofHom (eval₂RingHom θ u)) ≫ markedPolynomialChart K b ≫
      actualMarkedLogarithmicPlaneMap K =
    projectiveCoordinateProbe (θ.comp (algebraMap K (S K)))
      (fun j => originalMarkedPolynomialEvaluation K θ b u (markedProjLogCoordinate K j)) k h := by
  let ψ := originalMarkedPolynomialEvaluation K θ b u
  let F := markedProjLogGradedMap K
  have hC (a : K) : ψ (F (MvPolynomial.C a)) = (θ.comp (algebraMap K (S K))) a :=
    originalMarkedPolynomialEvaluation_logGround K θ b u a
  have hX (j : Fin 3) : F (MvPolynomial.X j) = markedProjLogCoordinate K j :=
    markedProjLogGradedMap_X K j
  have hF : IsUnit (ψ (F (MvPolynomial.X k))) := by rwa [hX]
  have h0 : ψ (f K (v K b)) = 1 := by
    change ψ (1 ⊗ₜ[B K] ProjectiveSmoothing.variableClass K (activeIndex b)) = 1
    cases b <;> rw [originalMarkedPolynomialEvaluation_variable] <;> rfl
  have hU : IsUnit (ψ (f K (v K b))) := by rw [h0]; exact isUnit_one
  let E := (actualMarkedLogarithmicProjIso K).hom
  let ρ := Spec.map (CommRingCat.ofHom (eval₂RingHom θ u))
  have hStart : ρ ≫ markedPolynomialChart K b ≫ actualMarkedLogarithmicPlaneMap K =
      (ρ ≫ markedPolynomialChart K b ≫ E) ≫ Proj.map F (markedProjLogGradedMap_relevant K) := by
    simp only [E, F, actualMarkedLogarithmicPlaneMap, Category.assoc]
  rw [hStart]
  have hProbe : ρ ≫ markedPolynomialChart K b ≫ E =
      homogeneousCoordinateProbe (G K) ψ (f K (v K b))
        ((f K).map_mem (ProjectiveSmoothing.variableClass_degree_one K (activeIndex b)))
        Nat.zero_lt_one hU := originalMarkedPolynomialChart_probe K θ b u
  rw [hProbe]
  rw [homogeneousCoordinateProbe_overlap (G K) ψ (f K (v K b)) (F (MvPolynomial.X k))
    ((f K).map_mem (ProjectiveSmoothing.variableClass_degree_one K (activeIndex b)))
    (F.map_mem (MvPolynomial.isHomogeneous_X K k)) Nat.zero_lt_one Nat.zero_lt_one hU hF]
  rw [homogeneousCoordinateProbe_graded_map_alongAlgebras (G K) ψ
    (θ.comp (algebraMap K (S K))) F (markedProjLogGradedMap_relevant K) hC k hF]
  simp only [hX]
  rfl

end WP.Geometry.GlobalConormal
