import Papers.WP.Proof.AlgebraicGeometry.FiniteCoefficientFinitelyPresentedAffineModels
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The finitely presented model of an actual affine scheme has the same
structural morphism after its original scalar change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1800000 in
-- Identify the actual scalar map through the tensor-product pullback isomorphism.
theorem exists_actualAffineFiniteCoefficientSchemeModel {K R : Type}
    [Field K] [CommRing R] [Algebra K R] {U : Scheme.{0}} [IsAffine U]
    (u : U ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation u] :
    ∃ s : Finset R, ∃ V : Scheme.{0}, ∃ r : V ⟶
        Spec (CommRingCat.of (affineFiniteCoefficientAlgebra K R s)),
      IsAffine V ∧ LocallyOfFinitePresentation r ∧
      ∃ e : U ≅ pullback (Spec.map (CommRingCat.ofHom
          (affineFiniteCoefficientAlgebra K R s).val.toRingHom)) r,
        e.hom ≫ pullback.fst _ r = u := by
  let A := Γ(U, ⊤)
  obtain ⟨a, ha⟩ := Spec.map_surjective (U.isoSpec.inv ≫ u)
  let : Algebra R A := a.hom.toAlgebra
  have hA : Algebra.FinitePresentation R A := by
    have h : LocallyOfFinitePresentation (Spec.map a) :=
      ha.symm ▸ inferInstanceAs (LocallyOfFinitePresentation (U.isoSpec.inv ≫ u))
    exact RingHom.finitePresentation_algebraMap.mp
      ((LocallyOfFinitePresentation.SpecMap_iff a).mp h)
  let : Algebra.FinitePresentation R A := hA
  obtain ⟨s, ⟨M⟩⟩ :=
    exists_finitelyPresentedAffineCoefficientModel (K := K) (R := R) (A := A)
  let B := affineFiniteCoefficientAlgebra K R s
  let : CommRing M.ring := M.commRing
  let : Algebra B M.ring := M.algebra
  let : Algebra.FinitePresentation B M.ring := M.finitePresentation
  let r : Spec (CommRingCat.of M.ring) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B M.ring))
  have hr : LocallyOfFinitePresentation r :=
    (LocallyOfFinitePresentation.SpecMap_iff _).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  let i : Spec A ≅ Spec (CommRingCat.of (R ⊗[B] M.ring)) :=
    Scheme.Spec.mapIso M.geometry.toRingEquiv.toCommRingCatIso.op
  let e := U.isoSpec ≪≫ i ≪≫ (pullbackSpecIso B R M.ring).symm
  refine ⟨s, Spec (CommRingCat.of M.ring), r, inferInstance, hr, e, ?_⟩
  change (U.isoSpec.hom ≫ i.hom ≫ (pullbackSpecIso B R M.ring).inv) ≫
    pullback.fst _ _ = u
  simp only [Category.assoc, pullbackSpecIso_inv_fst']
  change U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom M.geometry.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[B] M.ring))) = u
  have hComp : M.geometry.toRingHom.comp (algebraMap R (R ⊗[B] M.ring)) = a.hom :=
    RingHom.ext fun x => M.geometry.commutes x
  rw [← Spec.map_comp]
  change U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
    (M.geometry.toRingHom.comp (algebraMap R (R ⊗[B] M.ring)))) = u
  rw [hComp, CommRingCat.ofHom_hom, ha, Iso.hom_inv_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves
