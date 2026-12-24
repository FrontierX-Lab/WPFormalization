import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFrameCoordinate

/-! Actual transition scalars between two possibly different frame covers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open scoped DirectSum

namespace Coefficients

variable {X : Scheme.{0}} {M : X.Modules} {V : X.Opens}

section Linear

variable {R Z : Type} [CommRing R] [AddCommGroup Z] [Module R Z]
    (A B : Z ≃ₗ[R] R)

theorem transfer (z : Z) : B z = B (A.symm 1) * A z := by
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one,
    LinearEquiv.symm_apply_apply]

def ratio : Rˣ where
  val := B (A.symm 1)
  inv := A (B.symm 1)
  val_inv := (transfer A B (B.symm 1)).symm.trans (B.apply_symm_apply 1)
  inv_val := (transfer B A (A.symm 1)).symm.trans (A.apply_symm_apply 1)

end Linear

variable {ι κ : Type} (O : ι → X.Opens) (F : Frames M O)
    (P : κ → X.Opens) (G : Frames M P)
    (hO : iSup O = ⊤) (hP : iSup P = ⊤) {i : ι} {j : κ}

def relative (hi : V ≤ O i) (hj : V ≤ P j) : Γ(X,V)ˣ :=
  ratio (actualOpenFrameSections (F i) hi) (actualOpenFrameSections (G j) hj)

theorem coord_reframe (hi : V ≤ O i) (hj : V ≤ P j)
    (d : ℕ) (x : actualZariskiLineSectionRing O (change O F))
    (hx : x ∈ actualZariskiLineSectionRing_grade O (change O F) d) :
    coord P G hj ((viaIso O F P G hO hP (Iso.refl M)).hom x) =
      (relative O F P G hi hj : Γ(X,V)) ^ d * coord O F hi x := by
  obtain ⟨s,rfl⟩ := hx
  let f := actualRankOneSectionRing_isoOfSheafIso O F P G (Iso.refl M) hO hP
  let q := actualRankOnePowerSections_isoOfSheafIso O F P G (Iso.refl M) hO hP d
  let t := DirectSum.of (actualZariskiLinePowerSections O (change O F)) d s
  have ht : f t = DirectSum.of (actualZariskiLinePowerSections P (change P G)) d (q s) :=
    actualRankOneSectionRing_isoOfSheafIso_of O F P G (Iso.refl M) hO hP d s
  change coord P G hj (f t) = _ * coord O F hi t
  rw [ht]
  unfold t
  rw [coord_of, coord_of]
  let r := relative O F P G hi hj
  have he : ValuedPower.value s i hi =
      ((r⁻¹ : Γ(X,V)ˣ) : Γ(X,V)) ^ d * ValuedPower.value (q s) j hj :=
    ValuedPower.overlap O F P G hO hP s i j hi hj
  rw [he, ← mul_assoc, ← mul_pow]
  change _ = ((r : Γ(X,V)) * (r⁻¹ : Γ(X,V)ˣ)) ^ d * _
  rw [Units.mul_inv, one_pow, one_mul]

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
