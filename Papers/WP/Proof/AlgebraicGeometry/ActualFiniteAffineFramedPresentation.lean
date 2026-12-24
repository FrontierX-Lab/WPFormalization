import Papers.WP.Proof.AlgebraicGeometry.ActualAffineFramedModuleFinite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.LocalProperties.FinitePresentation

/-! Finite presentation of the original framed sections on an affine
inverse image of a finite map over a finitely presented family. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

private theorem framedPresentation {R : CommRingCat.{0}}
    (M : (Spec R).Modules) [M.IsQuasicoherent] {ι : Type} (O : ι → (Spec R).Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit ((Spec R).ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) : Module.FinitePresentation R Γ(M, ⊤) := by
  let T : Set R := {r | ∃ i, PrimeSpectrum.basicOpen r ≤ O i}
  have hCover : (⨆ r : T, PrimeSpectrum.basicOpen r.val) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top x)
    obtain ⟨_, ⟨r, rfl⟩, hx, hr⟩ :=
      Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := R)) hi
    exact Opens.mem_iSup.mpr ⟨⟨r, i, hr⟩, hx⟩
  have hSpan := PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp hCover
  rw [Subtype.range_val] at hSpan
  let A (r : T) : Type := Γ(Spec R, PrimeSpectrum.basicOpen r.val)
  let B (r : T) : Type := Γ(M, PrimeSpectrum.basicOpen r.val)
  let w (r : T) : Γ(M, ⊤) →ₗ[R] B r :=
    ((modulesSpecToSheaf.obj M).obj.map
      (homOfLE (show (PrimeSpectrum.basicOpen r.val : (Spec R).Opens) ≤ ⊤ from le_top)).op).hom
  have hLocalizing : IsLocalizing (modulesSpecToSheaf.obj M) :=
    (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance
  let (r : T) : IsLocalizedModule.Away r.val (w r) := hLocalizing r.val
  refine Module.FinitePresentation.of_localizationSpan' (Rₚ := A) T hSpan w fun r => ?_
  obtain ⟨i, hi⟩ := r.property
  exact Module.FinitePresentation.of_equiv (actualOpenFrameSections (F i) hi).symm

/-- A rank-one module with an actual cover by frames has a finite
presentation over the ring of each affine open. -/
theorem actualAffineOpenFramedModule_finitePresentation {X : Scheme.{0}} (M : X.Modules)
    [M.IsQuasicoherent] {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) (U : X.Opens) (hU : IsAffineOpen U) :
    Module.FinitePresentation Γ(X, U) Γ(M, U) := by
  let j := hU.fromSpec
  let N := M.restrict j
  let e : (Scheme.Modules.pullback j).obj M ≅ N :=
    ((Scheme.Modules.restrictFunctorIsoPullback j).app M).symm
  let V (i : ι) := j ⁻¹ᵁ O i
  let G := actualRankOneFrame_pullback O F j e hO
  have hV : iSup V = ⊤ := j.iSup_preimage_eq_top hO
  let : N.IsQuasicoherent := inferInstance
  let : Module.FinitePresentation Γ(X, U)
      ((moduleSpecΓFunctor (R := Γ(X, U))).obj (M.restrict hU.fromSpec)) := by
    change Module.FinitePresentation Γ(X, U) Γ(N, ⊤)
    exact framedPresentation N V G hV
  exact Module.FinitePresentation.of_equiv (MarkedCurves.affineOpenModuleSections M hU)

set_option maxHeartbeats 650000 in
-- Keep the coefficient action on the inverse image equal to the given affine pullback.
/-- If the composite family is locally of finite presentation then a finite map to
a finite-type target yields finitely presented sections on every target affine. -/
theorem actualFiniteFramedModule_affineSections_finitePresentation
    {X Y S : Scheme.{0}} [IsAffine S] (f : X ⟶ Y) (p : Y ⟶ S)
    [IsFinite f] [LocallyOfFiniteType p] [LocallyOfFinitePresentation (f ≫ p)]
    (M : X.Modules) [M.IsQuasicoherent] {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := Module.compHom Γ(M, f ⁻¹ᵁ U) (f.app U).hom
    Module.FinitePresentation Γ(Y, U) Γ(M, f ⁻¹ᵁ U) := by
  let A := Γ(Y, U)
  let B := Γ(X, f ⁻¹ᵁ U)
  let N := Γ(M, f ⁻¹ᵁ U)
  let : Algebra A B := (f.app U).hom.toAlgebra
  let : Module A N := Module.compHom N (f.app U).hom
  let : IsScalarTower A B N := IsScalarTower.of_compHom A B N
  have hu : U ≤ p ⁻¹ᵁ ⊤ := by rw [p.preimage_top]; exact le_top
  have hp : (f.app U).hom.FinitePresentation := by
    apply RingHom.FinitePresentation.of_comp_finiteType (p.appLE ⊤ U hu).hom
    · change ((p.appLE ⊤ U hu) ≫ f.app U).hom.FinitePresentation
      rw [f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      exact (f ≫ p).finitePresentation_appLE (isAffineOpen_top S) (hU.preimage f) _
    · exact p.finiteType_appLE (isAffineOpen_top S) hU hu
  let : Module.Finite A B := f.finite_app U hU
  let : Algebra.FinitePresentation A B := hp
  let : Module.FinitePresentation A B :=
    Module.FinitePresentation.of_finite_of_finitePresentation A B
  let : Module.FinitePresentation B N :=
    actualAffineOpenFramedModule_finitePresentation M O F hO _ (hU.preimage f)
  exact Module.FinitePresentation.trans A N B

end WP.AlgebraicGeometry
