import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingTotalIso
import Papers.WP.Proof.AlgebraicGeometry.AffineOpenModuleSections
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.RingTheory.Localization.Finiteness

/-! Actual unit frames on an affine scheme give finite global module
coefficients from principal localization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {R : CommRingCat.{0}} (M : (Spec R).Modules) [M.IsQuasicoherent]

/-- The true quasi-coherent module sections on an affine scheme are finite
if the sections on a principal cover are finite over their chart rings. -/
theorem actualAffineModule_finite_of_principalCover (T : Set R)
    (hT : Ideal.span T = ⊤)
    (hFinite : ∀ r : T, Module.Finite
      Γ(Spec R, PrimeSpectrum.basicOpen r.val) Γ(M, PrimeSpectrum.basicOpen r.val)) :
    Module.Finite R Γ(M, ⊤) := by
  let A (r : T) : Type := Γ(Spec R, PrimeSpectrum.basicOpen r.val)
  let B (r : T) : Type := Γ(M, PrimeSpectrum.basicOpen r.val)
  let w (r : T) : Γ(M, ⊤) →ₗ[R] B r :=
    ((modulesSpecToSheaf.obj M).obj.map
      (homOfLE (show (PrimeSpectrum.basicOpen r.val : (Spec R).Opens) ≤ ⊤ from le_top)).op).hom
  have hLocalizing : IsLocalizing (modulesSpecToSheaf.obj M) :=
    (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance
  let (r : T) : IsLocalizedModule.Away r.val (w r) := hLocalizing r.val
  exact Module.Finite.of_localizationSpan' (Rₚ := A) T hT w hFinite

/-- Sections of the genuine line over the affine scheme are finite over
its coordinate ring when its actual unit frames cover. -/
theorem actualAffineFramedModule_finite {ι : Type} (U : ι → (Spec R).Opens)
    (F : ∀ i, M.over (U i) ≅ SheafOfModules.unit ((Spec R).ringCatSheaf.over (U i)))
    (hU : iSup U = ⊤) :
    Module.Finite R Γ(M, ⊤) := by
  let T : Set R := {r | ∃ i, PrimeSpectrum.basicOpen r ≤ U i}
  have hCover : (⨆ r : T, PrimeSpectrum.basicOpen r.val) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.symm ▸ Opens.mem_top x)
    obtain ⟨_, ⟨r, rfl⟩, hx, hr⟩ :=
      Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := R)) hi
    exact Opens.mem_iSup.mpr ⟨⟨r, i, hr⟩, hx⟩
  have hSpan := PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp hCover
  rw [Subtype.range_val] at hSpan
  refine actualAffineModule_finite_of_principalCover M T hSpan fun r => ?_
  obtain ⟨i, hi⟩ := r.property
  let e := actualOpenFrameSections (F i) hi
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

/-- Genuine rank-one sections are finite over the actual coefficient ring
on every affine original open. -/
theorem actualAffineOpenFramedModule_finite {X : Scheme.{0}} (M : X.Modules)
    [M.IsQuasicoherent] {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) (U : X.Opens) (hU : IsAffineOpen U) :
    Module.Finite Γ(X, U) Γ(M, U) := by
  let j := hU.fromSpec
  let N := M.restrict j
  let e : (Scheme.Modules.pullback j).obj M ≅ N :=
    ((Scheme.Modules.restrictFunctorIsoPullback j).app M).symm
  let V (i : ι) := j ⁻¹ᵁ O i
  let G := actualRankOneFrame_pullback O F j e hO
  have hV : iSup V = ⊤ := by
    change (⨆ i, j ⁻¹ᵁ O i) = ⊤
    rw [← j.preimage_iSup, hO, j.preimage_top]
  let : N.IsQuasicoherent := inferInstance
  let : Module.Finite Γ(X, U)
      ((moduleSpecΓFunctor (R := Γ(X, U))).obj (M.restrict hU.fromSpec)) := by
    change Module.Finite Γ(X, U) Γ(N, ⊤)
    exact actualAffineFramedModule_finite N V G hV
  let E := MarkedCurves.affineOpenModuleSections M hU
  exact Module.Finite.of_surjective E.toLinearMap E.surjective

/-- A finite scheme morphism makes the actual affine sections of a genuine
rank-one source sheaf finite over the original target chart coordinates. -/
theorem actualFiniteFramedModule_affineSections_finite {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsFinite f] (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := Module.compHom Γ(M, f ⁻¹ᵁ U) (f.app U).hom
    Module.Finite Γ(Y, U) Γ(M, f ⁻¹ᵁ U) := by
  let A := Γ(Y, U)
  let B := Γ(X, f ⁻¹ᵁ U)
  let S := Γ(M, f ⁻¹ᵁ U)
  let : Algebra A B := (f.app U).hom.toAlgebra
  let : Module A S := Module.compHom S (f.app U).hom
  let : IsScalarTower A B S := IsScalarTower.of_compHom A B S
  let : Module.Finite A B := f.finite_app U hU
  let : Module.Finite B S := actualAffineOpenFramedModule_finite M O F hO _ (hU.preimage f)
  exact Module.Finite.trans B S

end WP.AlgebraicGeometry
