import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicProjCoordinates
import Papers.WP.Proof.Geometry.Node.SurjectiveGradedProjClosedImmersion
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveCoordinateProbeOverlap

/-! The fixed labels on the original three conic models are read using
the actual coordinate permutations of one projective plane. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev planeGrade := MvPolynomial.homogeneousSubmodule (Fin 3) K

/-- The coordinate permutations dictated by the original ordering of the
marks on the zero, reciprocal and reflected conics. -/
def markedLogCoordinatePermutation (i : Fin 3) : Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1] i

private def markedLogPlaneRenaming (i : Fin 3) : planeGrade K →+*ᵍ planeGrade K where
  __ := (MvPolynomial.rename (R := K) (markedLogCoordinatePermutation i)).toRingHom
  map_mem := by
    intro d p hp
    change p.IsHomogeneous d at hp
    exact hp.rename_isHomogeneous

private theorem markedLogPlaneRenaming_surjective (i : Fin 3) :
    Function.Surjective (markedLogPlaneRenaming K i) :=
  MvPolynomial.rename_surjective _ (markedLogCoordinatePermutation i).surjective

/-- Apply the original mark ordering to the fixed projective coordinates. -/
def markedLogPlanePermute (i : Fin 3) : Proj (planeGrade K) ⟶ Proj (planeGrade K) :=
  Proj.map (markedLogPlaneRenaming K i)
    (SurjectiveGradedProj.relevant _ (markedLogPlaneRenaming_surjective K i))

/-- The actual local morphism on each original conic, in the fixed global
order of the residues. -/
def actualMarkedLogarithmicLocalMap (i : Fin 3) :
    ProjectiveMarkedSmoothing.Family K ⟶ Proj (planeGrade K) :=
  actualMarkedLogarithmicPlaneMap K ≫ markedLogPlanePermute K i

private theorem markedLogPlaneRenaming_X (i j : Fin 3) :
    markedLogPlaneRenaming K i (MvPolynomial.X j) =
      MvPolynomial.X (markedLogCoordinatePermutation i j) :=
  MvPolynomial.rename_X _ _

private theorem planeProbe_coordinate_congr {D : Type} [CommRing D]
    (ψ : MvPolynomial (Fin 3) K →+* D) {a c : MvPolynomial (Fin 3) K} (h : a = c)
    (ha : a ∈ planeGrade K 1) (hc : c ∈ planeGrade K 1)
    (ua : IsUnit (ψ a)) (uc : IsUnit (ψ c)) :
    homogeneousCoordinateProbe (planeGrade K) ψ a ha Nat.zero_lt_one ua =
      homogeneousCoordinateProbe (planeGrade K) ψ c hc Nat.zero_lt_one uc := by
  subst c
  rfl

/-- An original affine probe on the fixed projective plane is reordered by
the actual morphism, preserving the same affine test scheme. -/
theorem projectiveCoordinateProbe_markedLogPlanePermute
    {D : Type} [CommRing D] (φ : K →+* D) (x : Fin 3 → D) (i k : Fin 3)
    (h : IsUnit (x (markedLogCoordinatePermutation i k))) :
    projectiveCoordinateProbe φ x (markedLogCoordinatePermutation i k) h ≫
      markedLogPlanePermute K i =
    projectiveCoordinateProbe φ (fun j => x (markedLogCoordinatePermutation i j)) k h := by
  let ψ := MvPolynomial.eval₂Hom φ x
  let F := markedLogPlaneRenaming K i
  have hC (a : K) : ψ (F (MvPolynomial.C a)) = φ a := by
    change ψ (MvPolynomial.rename (markedLogCoordinatePermutation i) (MvPolynomial.C a)) = _
    rw [MvPolynomial.rename_C]
    exact MvPolynomial.eval₂Hom_C _ _ _
  have hX (j : Fin 3) : ψ (F (MvPolynomial.X j)) = x (markedLogCoordinatePermutation i j) := by
    rw [markedLogPlaneRenaming_X]
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have hF : IsUnit (ψ (F (MvPolynomial.X k))) := by rwa [hX]
  have hShape : projectiveCoordinateProbe φ x (markedLogCoordinatePermutation i k) h =
      homogeneousCoordinateProbe (planeGrade K) ψ (F (MvPolynomial.X k))
        (F.map_mem (MvPolynomial.isHomogeneous_X K k)) Nat.zero_lt_one hF := by
    have hu : IsUnit (ψ (MvPolynomial.X (markedLogCoordinatePermutation i k))) := by
      change IsUnit
        (MvPolynomial.eval₂Hom φ x (MvPolynomial.X (markedLogCoordinatePermutation i k)))
      simpa only [MvPolynomial.eval₂Hom_X'] using h
    change homogeneousCoordinateProbe (planeGrade K) ψ
      (MvPolynomial.X (markedLogCoordinatePermutation i k))
      (MvPolynomial.isHomogeneous_X K _) Nat.zero_lt_one hu = _
    exact planeProbe_coordinate_congr K ψ (markedLogPlaneRenaming_X K i k).symm _ _ _ _
  rw [hShape, markedLogPlanePermute]
  rw [homogeneousCoordinateProbe_graded_map (planeGrade K) ψ φ F _ hC k hF]
  simp only [hX]

end WP.Geometry.GlobalConormal
