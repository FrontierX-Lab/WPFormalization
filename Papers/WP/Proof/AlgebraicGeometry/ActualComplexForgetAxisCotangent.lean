import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCotangentFrameScaling
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedConormalGenerator
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedResolveCollision
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreExists

/-! The cotangent generator at zero on a line admits an actual sheaf retraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)

theorem generator_split {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (ε : A →ₐ[R] R) (x : RingHom.ker ε.toRingHom)
    (l : (RingHom.ker ε.toRingHom).Cotangent →ₗ[R] R)
    (hl : l ((RingHom.ker ε.toRingHom).toCotangent x) = 1) :
    ∃ m : conormal (sectionMap ε) ⟶ unit (aff R),
      sectionImage (sectionMap ε) (generator ε x) ≫ m = 𝟙 _ := by
  let t := sectionImage (sectionMap ε) (generator ε x)
  let E := affineSectionConormalAssociatedIso ε
  let K := ModuleCat.of R (RingHom.ker ε.toRingHom).Cotangent
  let R₀ := CommRingCat.of R
  let a : K ⟶ ModuleCat.of R R := ModuleCat.ofHom l
  let u := (tilde.adjunction (R := R₀)).unit
  refine ⟨E.hom ≫ (tilde.functor R₀).map a ≫ tildeSelf.hom,?_⟩
  rw [← Category.assoc]
  apply (actualGlobalUnitSectionEquiv _).injective
  rw [actualGlobalUnitSectionEquiv_apply,actualGlobalUnitSectionEquiv_apply]
  change tildeSelf.hom.app ⊤ (((tilde.functor R₀).map a).app ⊤
    ((t ≫ E.hom).app ⊤ (1 : Γ(aff R, ⊤)))) = (1 : Γ(aff R, ⊤))
  let v := (RingHom.ker ε.toRingHom).toCotangent x
  have h : (t ≫ E.hom).app ⊤ (1 : Γ(aff R, ⊤)) = u.app K v := conormal_value ε x
  rw [h]
  have he := ConcreteCategory.congr_hom (u.naturality a) v
  change u.app (ModuleCat.of R R) (l v) = ((tilde.functor R₀).map a).app ⊤ (u.app K v) at he
  rw [← he,show l v = 1 from hl]
  exact map_one (Scheme.ΓSpecIso R₀).inv.hom

open Polynomial

variable (R : Type) [CommRing R]

abbrev aug : R[X] →ₐ[R] R := aeval (0 : R)

abbrev coord : RingHom.ker (aug R).toRingHom :=
  ⟨Polynomial.X,show (aug R) Polynomial.X = 0 by simp [aug]⟩

theorem axis_split :
    ∃ m : conormal (value (0 : R)) ⟶ unit (aff R),
      sectionImage (sectionMap (aug R)) (generator (aug R) (coord R)) ≫ m = 𝟙 _ := by
  let I := RingHom.ker (aug R).toRingHom
  let f : I →ₗ[R] R := {
    toFun p := p.val.coeff 1
    map_add' _ _ := coeff_add _ _ _
    map_smul' _ _ := coeff_smul _ _ _ }
  have hd (p : I) : Polynomial.X ∣ p.val := by
    apply X_dvd_iff.mpr
    have h : (aug R) p.val = 0 := p.property
    rw [coeff_zero_eq_eval_zero]
    exact h
  have h (p q : I) : f (p * q) = 0 := by
    change (p.val * q.val).coeff 1 = 0
    obtain ⟨u,hu⟩ := hd p
    obtain ⟨v,hv⟩ := hd q
    rw [hu,hv,mul_assoc,coeff_X_mul,mul_comm u, mul_assoc,coeff_X_mul_zero]
  refine generator_split (aug R) (coord R) (Ideal.Cotangent.lift f h) ?_
  exact coeff_X_one

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
