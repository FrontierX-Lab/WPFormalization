import Papers.WP.Proof.Geometry.Node.IntegralClosureRingTransport
import Papers.WP.Proof.Geometry.Node.NodeIntegralClosureSpec
import Mathlib.AlgebraicGeometry.Normalization

/-! The actual total-quotient Spec map and the ΓSpec identification of its
top normalization chart with the already proved polynomial branch product. -/
noncomputable section
namespace WP.Geometry.NodeNormalization
open Polynomial NodeAlgebra NodeBranchFinite AlgebraicGeometry CategoryTheory
open scoped WP.Geometry.NodeBranchFinite WP.Geometry.NodeNormalization

variable (K : Type*) [Field K]

def totalQuotientMorphism : Spec (CommRingCat.of (FractionRing (CoordinateRing K))) ⟶
    Spec (CommRingCat.of (CoordinateRing K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing K) (FractionRing (CoordinateRing K))))

abbrev GammaNode := Γ(Spec (CommRingCat.of (CoordinateRing K)), ⊤)
abbrev GammaTotal := Γ(Spec (CommRingCat.of (FractionRing (CoordinateRing K))), ⊤)

scoped instance normalizationGammaAlgebra : Algebra (GammaNode K) (GammaTotal K) :=
  (totalQuotientMorphism K).appTop.hom.toAlgebra

open scoped WP.Geometry.NodeNormalization

abbrev GammaClosure := integralClosure (GammaNode K) (GammaTotal K)

def gammaClosureVal : GammaClosure K →+* GammaTotal K := (GammaClosure K).val.toRingHom

def gammaValSpecMorphism : Spec (CommRingCat.of (GammaTotal K)) ⟶
    Spec (CommRingCat.of (GammaClosure K)) := Spec.map (CommRingCat.ofHom (gammaClosureVal K))

def gammaNodeEquiv : GammaNode K ≃+* CoordinateRing K :=
  (Scheme.ΓSpecIso (CommRingCat.of (CoordinateRing K))).commRingCatIsoToRingEquiv

def gammaTotalEquiv : GammaTotal K ≃+* FractionRing (CoordinateRing K) :=
  (Scheme.ΓSpecIso (CommRingCat.of (FractionRing (CoordinateRing K)))).commRingCatIsoToRingEquiv

theorem gamma_square :
    (algebraMap (CoordinateRing K) (FractionRing (CoordinateRing K))).comp
      (gammaNodeEquiv K).toRingHom =
    (gammaTotalEquiv K).toRingHom.comp (algebraMap (GammaNode K) (GammaTotal K)) := by
  exact congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (algebraMap (CoordinateRing K) (FractionRing (CoordinateRing K))))).symm

def gammaClosureEquiv : GammaClosure K ≃+* ClosureRing K :=
  IntegralClosureTransport.equiv (gammaNodeEquiv K) (gammaTotalEquiv K) (gamma_square K)

theorem gammaClosureEquiv_base (r : GammaNode K) :
    gammaClosureEquiv K (algebraMap (GammaNode K) (GammaClosure K) r) =
      algebraMap (CoordinateRing K) (ClosureRing K) (gammaNodeEquiv K r) :=
  IntegralClosureTransport.equiv_algebraMap _ _ _ r

theorem gammaClosureEquiv_coe (x : GammaClosure K) :
    (gammaClosureEquiv K x).val = gammaTotalEquiv K x.val := rfl

def gammaBranchEquiv : GammaClosure K ≃+* BranchProduct K :=
  (gammaClosureEquiv K).trans (integralClosureEquiv K).symm.toRingEquiv

theorem gammaBranchEquiv_apply (x : GammaClosure K) : gammaBranchEquiv K x =
    (integralClosureEquiv K).symm (gammaClosureEquiv K x) :=
  RingEquiv.trans_apply _ _ x

theorem gammaBranchEquiv_base (r : GammaNode K) :
    gammaBranchEquiv K (algebraMap (GammaNode K) (GammaClosure K) r) =
      branchInclusion K (gammaNodeEquiv K r) := by
  rw [gammaBranchEquiv_apply, gammaClosureEquiv_base]
  exact (integralClosureEquiv K).symm.commutes _

theorem gammaBranchEquiv_ambient (x : GammaClosure K) :
    branchTotalQuotientEmbedding K (gammaBranchEquiv K x) = gammaTotalEquiv K x.val := by
  rw [gammaBranchEquiv_apply]
  have h := integralClosureEquiv_coe K ((integralClosureEquiv K).symm (gammaClosureEquiv K x))
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm.trans (gammaClosureEquiv_coe K x)

end WP.Geometry.NodeNormalization
