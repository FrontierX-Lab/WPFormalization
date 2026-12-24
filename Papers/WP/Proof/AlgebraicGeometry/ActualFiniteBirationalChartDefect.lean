import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteModuleClosedSupport
import Papers.WP.Proof.AlgebraicGeometry.ActualDominantFiniteNativeH1Comparison
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Artinian

/-! The quotient of original affine sections by a finite birational
comparison on an integral curve is finite over the original ground field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem finiteCokernel_of_denominators
    (K A B : Type) [Field K] [CommRing A] [IsDomain A] [Ring.KrullDimLE 1 A]
    [Algebra K A] [Algebra.FiniteType K A] [CommRing B] [Algebra A B] [Algebra K B]
    [IsScalarTower K A B] [Module.Finite A B]
    (h : ∀ b : B, ∃ p : A, p ≠ 0 ∧ ∃ a : A, algebraMap A B p * b = algebraMap A B a) :
    Module.Finite K (B ⧸ ((Algebra.linearMap A B).range.restrictScalars K)) := by
  let N := (Algebra.linearMap A B).range
  let M := B ⧸ N
  have hT : Module.IsTorsion A M := by
    intro x
    obtain ⟨b, rfl⟩ := N.mkQ_surjective x
    obtain ⟨p, hp, a, ha⟩ := h b
    refine ⟨⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hp⟩, ?_⟩
    change p • N.mkQ b = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨a, by simpa only [Algebra.linearMap_apply, Algebra.smul_def] using ha.symm⟩
  obtain ⟨p, hp, hp'⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hT
  have hFin : Module.Finite K M := actualFiniteModule_finiteGround_of_closedSupport K A M
    (fun x hx => x.isPrime.isMaximal_of_ne_bot (fun he => by
      have hAnn := Module.mem_support_iff_of_finite.mp hx
      rw [← Submodule.annihilator_top] at hAnn
      exact (mem_nonZeroDivisors_iff_ne_zero.mp hp')
        (by simpa only [he, Ideal.mem_bot] using hAnn hp)))
  exact Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv K N).symm

variable {K : Type} [Field K] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (f : Y ⟶ X) [IsFinite f] [IsDominant f]

omit [IsFinite f] in
private theorem dominant_maps_generic : f (genericPoint Y) = genericPoint X := by
  apply ((genericPoint_spec X).eq _).symm
  convert (genericPoint_spec Y).image f.continuous using 1
  simpa only [Set.image_univ] using f.denseRange.closure_eq.symm

omit [IsFinite f] in
private theorem denominators_of_generic_stalk_surjective (U : X.Opens)
    (hU : IsAffineOpen U) [Nonempty U]
    (h : Function.Surjective (f.stalkMap (genericPoint Y))) :
    ∀ b : Γ(Y, f ⁻¹ᵁ U), ∃ p : Γ(X, U), p ≠ 0 ∧ ∃ a : Γ(X, U),
      f.app U p * b = f.app U a := by
  have hGen : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have hh := dominant_maps_generic f
  have hsep : Inseparable (genericPoint X) (f (genericPoint Y)) := by rw [hh]
  let F : X.functionField ⟶ Y.functionField :=
    (X.presheaf.stalkCongr hsep).hom ≫ f.stalkMap (genericPoint Y)
  have hF : Function.Surjective F := h.comp
    (ConcreteCategory.bijective_of_isIso (X.presheaf.stalkCongr hsep).hom).surjective
  have hYU : genericPoint Y ∈ f ⁻¹ᵁ U := (show f (genericPoint Y) ∈ U by rw [hh]; exact hGen)
  let : Nonempty (f ⁻¹ᵁ U : Y.Opens) := ⟨⟨_, hYU⟩⟩
  let A := Γ(X, U)
  let : IsFractionRing A X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  have hComp (a : A) : F (algebraMap A X.functionField a) =
      Y.germToFunctionField (f ⁻¹ᵁ U) (f.app U a) := by
    have hg : X.presheaf.germ U (genericPoint X) hGen ≫ (X.presheaf.stalkCongr hsep).hom =
        X.presheaf.germ U (f (genericPoint Y)) hYU := by
      rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.germ_stalkSpecializes]
    change (X.presheaf.germ U (genericPoint X) hGen ≫ F) a = _
    rw [show F = (X.presheaf.stalkCongr hsep).hom ≫ f.stalkMap (genericPoint Y) from rfl,
      ← Category.assoc, hg]
    exact f.germ_stalkMap_apply U (genericPoint Y) hYU a
  intro b
  obtain ⟨c, hc⟩ := hF (Y.germToFunctionField (f ⁻¹ᵁ U) b)
  obtain ⟨⟨a, p⟩, hp⟩ := IsLocalization.surj A⁰ c
  refine ⟨p, nonZeroDivisors.coe_ne_zero p, a, ?_⟩
  apply Y.germToFunctionField_injective (f ⁻¹ᵁ U)
  rw [map_mul, ← hComp, ← hComp a, ← hc, mul_comm, ← map_mul, hp]

set_option maxHeartbeats 1050000 in
-- Identify both scalar actions on the actual finite affine section cokernel.
/-- For the original affine chart of an integral curve, the finite birational
structure coefficient map has finite cokernel over the original ground. -/
theorem actualFiniteBirationalChartDefect_finite (hDim : topologicalKrullDim X ≤ 1)
    (hGeneric : Function.Surjective (f.stalkMap (genericPoint Y)))
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    Module.Finite K (((affineGroundStructureModuleSheaf (f ≫ q)).obj.obj (op (f ⁻¹ᵁ U))) ⧸
      (actualGroundStructureSectionMap q f U).range) := by
  let A := Γ(X, U)
  let B := Γ(Y, f ⁻¹ᵁ U)
  let γ := affineGroundConstants q U
  let δ := affineGroundConstants (f ≫ q) (f ⁻¹ᵁ U)
  let η := f.app U
  let : Algebra K A := γ.hom.toAlgebra
  let : Algebra K B := δ.hom.toAlgebra
  let : Algebra A B := η.hom.toAlgebra
  have hRing : γ ≫ η = δ := by
    rw [show η = f.appLE U (f ⁻¹ᵁ U) le_rfl from f.app_eq_appLE]
    simp only [γ, δ, affineGroundConstants, Category.assoc, Scheme.Hom.appLE_comp_appLE]
  let : IsScalarTower K A B :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hRing.symm)
  have hFiniteType : γ.hom.FiniteType :=
    RingHom.FiniteType.comp (q.finiteType_appLE (isAffineOpen_top _) hU (by simp))
      (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv).surjective)
  let : Algebra.FiniteType K A := hFiniteType
  let : Module.Finite A B := f.finite_app U hU
  let : IsDomain A := inferInstanceAs (IsDomain Γ(X, U))
  let : Ring.KrullDimLE 1 A := by
    rw [Ring.krullDimLE_iff, Nat.cast_one, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A]
    change topologicalKrullDim (Spec A) ≤ 1
    rw [← IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph]
    exact (topologicalKrullDim_subspace_le X U).trans hDim
  have hFin := finiteCokernel_of_denominators K A B
    (denominators_of_generic_stalk_surjective f U hU hGeneric)
  have he : (Algebra.linearMap A B).range.restrictScalars K =
      (actualGroundStructureSectionMap q f U).range := by
    ext b
    rfl
  rwa [he] at hFin

/-- Finite native H¹ descends through an actual finite birational map of
integral curves over the original field. -/
theorem actualNativeStructureH1_finite_of_finiteBirational [CompactSpace X]
    (hDim : topologicalKrullDim X ≤ 1)
    (hGeneric : Function.Surjective (f.stalkMap (genericPoint Y)))
    [Module.Finite K (nativeStructureCohomology (f ≫ q) 1)] :
    Module.Finite K (nativeStructureCohomology q 1) := by
  let A := X.affineCover.finiteSubcover
  let j := (Fintype.equivFin A.I₀).symm
  let U (i : Fin (Fintype.card A.I₀)) := (A.f (j i)).opensRange
  have hAff (i : Fin (Fintype.card A.I₀)) : IsAffineOpen (U i) := by
    let : IsAffine (A.X (j i)) := by dsimp [A]; infer_instance
    exact isAffineOpen_opensRange (A.f (j i))
  have hCov : iSup U = ⊤ :=
    (j.surjective.iSup_comp (fun i => (A.f i).opensRange)).trans A.iSup_opensRange
  apply actualNativeStructureH1_finite_of_finiteDominantChartDefect q f U hCov hAff
  intro i
  let x : X := (j i).val
  let : Nonempty (U i) := ⟨⟨x, X.affineCover.covers x⟩⟩
  exact actualFiniteBirationalChartDefect_finite q f hDim hGeneric (U i) (hAff i)

end WP.AlgebraicGeometry.MarkedCurves
