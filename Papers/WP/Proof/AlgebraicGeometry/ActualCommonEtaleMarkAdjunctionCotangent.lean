import Papers.WP.Proof.AlgebraicGeometry.ActualAffineEtaleMarkedConormal
import Papers.WP.Proof.AlgebraicGeometry.RelativeMarkedCommonEtaleIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualExpandedMarkAdjunctionCotangent

/-! Genuine common étale marked charts preserve the original nodal adjunction readout. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open AlgebraicGeometry CategoryTheory
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison WP.AlgebraicGeometry
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {B R A S : Type} [CommRing B] [CommRing R] [CommRing A] [CommRing S]
  [Algebra B R] [Algebra B A] [Algebra B S] [IsNoetherianRing S]

private abbrev affineSection {A : Type} [CommRing A] [Algebra B A] (p : A →ₐ[B] B) :=
  Spec.map (CommRingCat.ofHom p.toRingHom)

/-- Both original conormal sheaves are identified through their canonical
comparisons on an actual common étale affine marked chart. -/
theorem actualCommonEtaleAffineMarkedConormalIso
    (p : R →ₐ[B] B) (o : A →ₐ[B] B) (q : S →ₐ[B] B)
    (j : R →ₐ[B] S) (k : A →ₐ[B] S)
    (hj : j.toRingHom.Etale) (hk : k.toRingHom.Etale)
    (hp : q.comp j = p) (ho : q.comp k = o) :
    Nonempty (conormal (affineSection p) ≅ conormal (affineSection o)) := by
  obtain ⟨d, _, q', c, _, hq', q'', hq'', hKerP, hKerO⟩ :=
    relativeMarkedCommonEtaleIdeal p o q j k hj.formallyEtale hk.formallyEtale hp ho
  let S' := Localization.Away d
  let T := Localization.Away c
  let u := (IsScalarTower.toAlgHom B S' T).comp (IsScalarTower.toAlgHom B S S')
  let a := u.comp j
  let b := u.comp k
  have hQ : q''.comp u = q := by
    ext s
    change q'' (algebraMap S' T (algebraMap S S' s)) = q s
    rw [hq'', hq']
  have hP : q''.comp a = p := (AlgHom.comp_assoc _ _ _).symm.trans (congrArg (·.comp j) hQ |>.trans hp)
  have hO : q''.comp b = o := (AlgHom.comp_assoc _ _ _).symm.trans (congrArg (·.comp k) hQ |>.trans ho)
  have hD : (algebraMap S S').Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat S' (Submonoid.powers d))
  have hC : (algebraMap S' T).Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T (Submonoid.powers c))
  have hU : u.toRingHom.Flat := hD.comp hC
  have hA : a.toRingHom.Flat := (RingHom.Etale.iff_flat_and_formallyUnramified.mp hj).1.comp hU
  have hB : b.toRingHom.Flat := (RingHom.Etale.iff_flat_and_formallyUnramified.mp hk).1.comp hU
  let α := conormalMap (affineSection p) (affineSection q'') (Spec.map (CommRingCat.ofHom a.toRingHom))
    (𝟙 _) (actualAffineFlatSection_markSquare p q'' a hP)
  let β := conormalMap (affineSection o) (affineSection q'') (Spec.map (CommRingCat.ofHom b.toRingHom))
    (𝟙 _) (actualAffineFlatSection_markSquare o q'' b hO)
  have iα : IsIso α := actualAffineFlatSection_conormalMap_isIso p q'' a hP hA hKerP.symm
  have iβ : IsIso β := actualAffineFlatSection_conormalMap_isIso o q'' b hO hB hKerO.symm
  exact ⟨((Scheme.Modules.pullbackId _).app (conormal (affineSection p))).symm ≪≫
    @asIso _ _ _ _ α iα ≪≫ (@asIso _ _ _ _ β iβ).symm ≪≫
    (Scheme.Modules.pullbackId _).app (conormal (affineSection o))⟩

/-- On any genuine common étale affine chart with the actual expanded
Laurent mark, the original marked conormal reads as the native adjunction
fibre of the actual old nodal equation. -/
theorem actualCommonEtaleAffineMark_oldAdjunctionFibreIso
    (u v : B) (p : R →ₐ[B] B) (q : S →ₐ[B] B)
    (j : R →ₐ[B] S) (k : LaurentPolynomial B →ₐ[B] S)
    (hj : j.toRingHom.Etale) (hk : k.toRingHom.Etale)
    (hp : q.comp j = p) (hkMark : q.comp k = laurentMark B) :
    letI := expandedMark_originalAdjunctionCoefficientAlgebra u v
    letI := actualUniversalNodeNativeAdjunctionModule B (u * v)
    Nonempty (conormal (affineSection p) ≅ tilde (ModuleCat.of B
      (B ⊗[NodeTensor.CoordinateRing B (u * v)] actualUniversalNodeNativeAdjunction B (u * v)))) := by
  let : Algebra (NodeTensor.CoordinateRing B (u * v)) B := expandedMark_originalAdjunctionCoefficientAlgebra u v
  let : Module (NodeTensor.CoordinateRing B (u * v)) (actualUniversalNodeNativeAdjunction B (u * v)) :=
    actualUniversalNodeNativeAdjunctionModule B (u * v)
  obtain ⟨e⟩ := actualCommonEtaleAffineMarkedConormalIso p (laurentMark B) q j k hj hk hp hkMark
  exact ⟨e ≪≫ affineSectionConormalAssociatedIso (laurentMark B) ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso (expandedMark_oldAdjunctionFibreCotangentIso u v).symm.toModuleIso⟩

end WP.AlgebraicGeometry.MarkedCurves
