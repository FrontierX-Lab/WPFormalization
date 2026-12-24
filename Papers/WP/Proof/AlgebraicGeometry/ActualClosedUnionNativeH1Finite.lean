import Papers.WP.Proof.AlgebraicGeometry.ActualClosedUnionNativeCohomology
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! Native first structure cohomology is finite on an actual reduced
closed union with finite component cohomologies and finite attachment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1400000 in
-- Read the finite kernel and image in the actual short exact Čech sequence.
/-- Finiteness of both original closed pieces' native H¹ and of their
original attaching scheme implies finiteness of native H¹ on the union. -/
theorem actualClosedUnion_nativeH1_finite {K : Type} [Field K] {X : Scheme.{0}}
    [X.IsSeparated] [CompactSpace X] (q : X ⟶ Spec (CommRingCat.of K))
    (I J : X.IdealSheafData) (hIJ : I ⊓ J = ⊥)
    [IsFinite ((I ⊔ J).subschemeι ≫ q)]
    [Module.Finite K (nativeStructureCohomology (I.subschemeι ≫ q) 1)]
    [Module.Finite K (nativeStructureCohomology (J.subschemeι ≫ q) 1)] :
    Module.Finite K (nativeStructureCohomology q 1) := by
  let A := X.affineCover.finiteSubcover
  let i := (Fintype.equivFin A.I₀).symm
  let U (k : Fin (Fintype.card A.I₀)) := (A.f (i k)).opensRange
  have hAff (k : Fin (Fintype.card A.I₀)) : IsAffineOpen (U k) := by
    let : IsAffine (A.X (i k)) := by dsimp [A]; infer_instance
    exact isAffineOpen_opensRange (A.f (i k))
  have hCov : iSup U = ⊤ :=
    (i.surjective.iSup_comp (fun i => (A.f i).opensRange)).trans A.iSup_opensRange
  let p := (I ⊔ J).subschemeι ≫ q
  let Z := (I ⊔ J).subscheme
  let : IsAffine Z := isAffine_of_isAffineHom p
  let E := actualClosedUnionOrderedCechShortComplex U q I J
  let h := actualClosedUnionOrderedCech_shortExact U q I J hIJ hAff
  let h01 : (ComplexShape.up ℕ).Rel 0 1 := rfl
  let δ := (h.δ 0 1 h01).hom
  let b := (HomologicalComplex.homologyMap E.f 1).hom
  let e := actualFiniteOrderedCechHomologyOneEquivNativeStructure q U hCov hAff
  let eMid := actualClosedUnion_middleHomologyOneEquiv U q I J hCov hAff
  let e₀ := actualFiniteOrderedCechTopEquivHomologyZero
    (actualClosedPartGroundStructureSheaf q (I ⊔ J)) U hCov
  have hδ : Function.Exact δ b :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h.homology_exact₁ 0 1 h01)
  have ht : affineGroundConstants p ⊤ = affineGroundConstantsTop p :=
    congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ w) p.appLE_eq_app
  have hK : (affineGroundConstants p ⊤).hom.Finite := by
    rw [ht, affineGroundConstantsTop]
    exact RingHom.Finite.comp (p.finite_app ⊤ (isAffineOpen_top _))
      (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv).surjective)
  let : Module.Finite K ((actualClosedPartGroundStructureSheaf q (I ⊔ J)).obj.obj (op ⊤)) := by
    change Module.Finite K ((affineGroundStructureModuleSheaf p).obj.obj (op (⊤ : Z.Opens)))
    exact hK
  let : Module.Finite K (E.X₃.homology 0) := Module.Finite.equiv e₀
  let : Module.Finite K (E.X₂.homology 1) := Module.Finite.equiv eMid.symm
  have hKr : LinearMap.range δ = LinearMap.ker b := (LinearMap.exact_iff.mp hδ).symm
  let : Module.Finite K δ.range :=
    Module.Finite.of_surjective δ.rangeRestrict δ.surjective_rangeRestrict
  let : Module.Finite K b.ker := hKr ▸ (inferInstance : Module.Finite K δ.range)
  let : Module.Finite K (E.X₁.homology 1 ⧸ b.ker) :=
    Module.Finite.equiv b.quotKerEquivRange.symm
  let : Module.Finite K (E.X₁.homology 1) := Module.Finite.of_submodule_quotient b.ker
  let eX : E.X₁.homology 1 ≃ₗ[K] nativeStructureCohomology q 1 := e
  exact Module.Finite.equiv eX

end WP.AlgebraicGeometry.MarkedCurves
