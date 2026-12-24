import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGroundCoordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedOpenEvaluationScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTargetSectionMap

/-! The homogeneous coordinate and the actual augmented affine section chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.AlgebraicGeometry.CurveGenus

namespace Coefficients

variable {X : Scheme.{0}} {M N : X.Modules} {ι κ : Type}
    (O : ι → X.Opens) (F : Frames M O) (P : κ → X.Opens)
    (G : Frames N P) (a : M ⟶ N) (hO : iSup O = ⊤) (hP : iSup P = ⊤)

local notation "W" => joint O P
local notation "L" => jointLeft O F P
local notation "J" => jointRight O P G
local notation "hc" => joint_cover O P hO hP

variable {R : Type} [CommRing R] (p : X ⟶ Spec (CommRingCat.of R))

def coordAlg {i : ι} {V : X.Opens} (hi : V ≤ O i) :
    letI := (affineGroundConstants p V).hom.toAlgebra
    actualAffineSectionRing p O (change O F) →ₐ[R] Γ(X,V) := by
  letI := (affineGroundConstants p V).hom.toAlgebra
  refine { (groundCoord O F p hi) with commutes' := ?_ }
  intro r
  have hh := coord_scalar O F hi (affineGroundConstantsTop p r)
  have he : affineGroundConstantsTop p ≫
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op = affineGroundConstants p V := by
    unfold affineGroundConstantsTop affineGroundConstants
    rw [Category.assoc]
    rfl
  exact hh.trans (ConcreteCategory.congr_hom he r)

theorem augmentation (s : Spec (CommRingCat.of R) ⟶ X) [IsClosedImmersion s]
    (hs : s ≫ p = 𝟙 _) (U : X.affineOpens) (hu : s ⁻¹ᵁ U.val = ⊤) :
    letI := (affineGroundConstants p U.val).hom.toAlgebra
    RingHom.ker (actualMarkedOpenEvaluationAlgHom p s hs U.val hu.ge).toRingHom =
      s.ker.ideal U := by
  let := (affineGroundConstants p U.val).hom.toAlgebra
  change RingHom.ker (affineTargetSectionMap s hu).hom = _
  rw [Scheme.Hom.ker_apply, affineTargetSectionMap_eq_app_transport, CommRingCat.hom_comp]
  apply RingHom.ker_comp_of_injective
  exact (ConcreteCategory.bijective_of_isIso _).1

def jet {i : ι} {V : X.Opens} (hi : V ≤ O i) (t : Γ(X,V)) (d : ℕ) :
    letI := (affineGroundConstants p V).hom.toAlgebra
    actualAffineSectionRing p O (change O F) →ₗ[R] Jets.Q t d := by
  letI := (affineGroundConstants p V).hom.toAlgebra
  exact (Jets.mk (R := R) t d).toLinearMap.comp (coordAlg O F p hi).toLinearMap

theorem jet_vanish {i : ι} {j : κ} {V : X.Opens} (hi : V ≤ O i) (hj : V ≤ P j)
    (t : Γ(X,V))
    (ht : t ∣ openCoefficientRestriction (le_inf hi hj) (value W L J a (i,j)))
    (d : ℕ) (x : actualAffineSectionRing p O (change O F))
    (hx : x ∈ actualAffineSectionRing_grade p O (change O F) d) :
    jet P G p hj t d (groundMap O F P G a hO hP p x) = 0 := by
  change Ideal.Quotient.mk (Ideal.span {t ^ d})
    (groundCoord P G p hj (groundMap O F P G a hO hP p x)) = 0
  rw [ground_coord O F P G a hO hP p hi hj d x hx,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht d) _

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
