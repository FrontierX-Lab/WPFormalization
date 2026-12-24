import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedNodeConductorPullbackIdeal
import Mathlib.RingTheory.TensorProduct.Quotient

/-! The actual affine geometric closed-ideal kernel is read in the
original ring through the literal global Spec ring isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A B : Type} [CommRing A] [CommRing B] (a : A →+* B)

set_option maxHeartbeats 1000000 in
-- Transport the literal kernel through both actual affine section isomorphisms.
/-- The genuine top affine ideal cutting out the actual Spec morphism
reads as the kernel of the exact original ring map. -/
theorem actualSpecMap_topKernelIdeal_map_ΓSpecIso :
    let A₀ := CommRingCat.of A
    let X := Spec A₀
    let f := Spec.map (CommRingCat.ofHom a)
    (f.ker.ideal ⟨⊤, isAffineOpen_top X⟩).map (Scheme.ΓSpecIso A₀).hom.hom =
      RingHom.ker a := by
  let A₀ := CommRingCat.of A
  let B₀ := CommRingCat.of B
  let c := CommRingCat.ofHom a
  let X := Spec A₀
  let f := Spec.map c
  let α := Scheme.ΓSpecIso A₀
  let β := Scheme.ΓSpecIso B₀
  have h := Scheme.ΓSpecIso_naturality c
  change f.appTop ≫ β.hom = α.hom ≫ c at h
  let I := RingHom.ker (f.appTop.hom)
  have hI : f.ker.ideal ⟨⊤, isAffineOpen_top X⟩ = I := by
    simp only [Scheme.Hom.ker_apply]
    rfl
  change (f.ker.ideal ⟨⊤, isAffineOpen_top X⟩).map α.hom.hom = RingHom.ker a
  rw [hI]
  have hKer : I.comap α.inv.hom = RingHom.ker a := by
    ext x
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
    have hh := ConcreteCategory.congr_hom h (α.inv x)
    have hInv : α.hom (α.inv x) = x := ConcreteCategory.congr_hom α.inv_hom_id x
    change β.hom (f.appTop (α.inv x)) = a (α.hom (α.inv x)) at hh
    rw [hInv] at hh
    rw [← hh, map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso β.hom).injective]
  rw [← hKer]
  exact Ideal.map_comap_of_equiv α.commRingCatIsoToRingEquiv

set_option maxHeartbeats 1500000 in
-- Compute the actual closed pullback by the genuine quotient tensor square.
/-- The geometric inverse image of an affine ideal has the original
extended coefficient ideal on the genuine affine inverse image. -/
theorem actualSpecQuotientIdeal_comap_map_ΓSpecIso (I : Ideal A) :
    let k := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let f := Spec.map (CommRingCat.ofHom a)
    ((k.ker.comap f).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of B))⟩).map
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom = I.map a := by
  let k := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let f := Spec.map (CommRingCat.ofHom a)
  let _ : Algebra A B := a.toAlgebra
  let U := A ⧸ I
  let P := B ⊗[A] U
  let b := Spec.map (CommRingCat.ofHom (algebraMap B P))
  let c := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : U →ₐ[A] P).toRingHom)
  let _ : IsClosedImmersion k :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk I))
      Ideal.Quotient.mk_surjective
  have H : IsPullback b c f k :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A B U)
  have hKer : b.ker = k.ker.comap f := by
    rw [← H.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion k f
  change ((k.ker.comap f).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of B))⟩).map
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom = _
  rw [← hKer]
  have hk := actualSpecMap_topKernelIdeal_map_ΓSpecIso (algebraMap B P)
  change (b.ker.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of B))⟩).map _ =
    RingHom.ker (algebraMap B P) at hk
  rw [hk]
  let E := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
  ext x
  rw [RingHom.mem_ker]
  have hE : E (Ideal.Quotient.mk (I.map a) x) = algebraMap B P x :=
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk B I x
  rw [← hE, map_eq_zero_iff _ E.injective, Ideal.Quotient.eq_zero_iff_mem]

set_option maxHeartbeats 1400000 in
-- Recover the original affine closed ideal from its literal coefficient ideal before base change.
/-- Affine geometric ideal pullback extends the original coefficient
ideal through the literal map of affine rings. -/
theorem actualSpecIdealSheaf_comap_map_ΓSpecIso (I : (Spec (CommRingCat.of A)).IdealSheafData) :
    let f := Spec.map (CommRingCat.ofHom a)
    ((I.comap f).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of B))⟩).map
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom =
    ((I.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of A))⟩).map
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom).map a := by
  let X := Spec (CommRingCat.of A)
  let E := (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let J := (I.ideal U).map E.toRingHom
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  have hJ : RingHom.ker (Ideal.Quotient.mk J) = J := by
    ext x
    rw [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  have hQ : (q.ker.ideal U).map E.toRingHom = J :=
    (actualSpecMap_topKernelIdeal_map_ΓSpecIso (Ideal.Quotient.mk J)).trans hJ
  have hI : I = q.ker := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    apply Ideal.comap_injective_of_surjective E.symm.toRingHom E.symm.surjective
    change (I.ideal U).comap E.symm.toRingHom = (q.ker.ideal U).comap E.symm.toRingHom
    exact (Ideal.map_comap_of_equiv (I := I.ideal U) E).symm.trans
      (hQ.symm.trans (Ideal.map_comap_of_equiv (I := q.ker.ideal U) E))
  let f := Spec.map (CommRingCat.ofHom a)
  change ((I.comap f).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of B))⟩).map
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom = J.map a
  rw [hI]
  exact actualSpecQuotientIdeal_comap_map_ΓSpecIso a J

section Nodal

variable {K : Type} [Field K] {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
  (R : Type) [CommRing R] [_root_.IsReduced R] [IsNoetherianRing R]
  (i : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion i]
  (T : Type) [CommRing T] [Algebra R T] [Algebra.Etale R T]
  [Algebra (CoordinateRing K) T] [Algebra.Etale (CoordinateRing K) T]

private local instance : Algebra (CoordinateRing K) K := (nodeResidue K).toRingHom.toAlgebra
private local instance : Algebra (CoordinateRing K) (BranchProduct K) := branchProductAlgebra K
private local instance (priority := 2000) : Module (CoordinateRing K) (BranchProduct K) :=
  Algebra.toModule
private abbrev B₀ := T ⊗[CoordinateRing K] BranchProduct K
private abbrev Y := Spec (CommRingCat.of (B₀ (K := K) T))
private abbrev d := pullback.fst (actualGenericStalkCoproductMap X).fromNormalization
  (actualNodalSingularι q)
private abbrev e := actualGenericNormalization_nodeChartToGlobal (K := K) R i T

set_option maxHeartbeats 1400000 in
-- Use the original Cartesian conductor diagram and the exact branch-origin residue maps.
/-- In the affine normalized étale chart, the original global
conductor is cut out by the actual coefficient conductor ideal. -/
theorem actualNormalizedNodeConductor_originalRingIdeal
    (h : (Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫ i) ≫ q =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing K) T)) ≫ nodeGround K) :
    (((d q).ker.comap (e (K := K) R i T)).ideal
      ⟨⊤, isAffineOpen_top (Y (K := K) T)⟩).map
      (Scheme.ΓSpecIso (CommRingCat.of (B₀ (K := K) T))).hom.hom =
        conductor T (0 : B₀ (K := K) T) := by
  rw [← actualNormalizedNodeConductor_ker_eq_comap_global q R i T h]
  let a := ((actualFlatNodeNormalization_eval K T false).prod
    (actualFlatNodeNormalization_eval K T true)).toRingHom
  exact (actualSpecMap_topKernelIdeal_map_ΓSpecIso a).trans
    (actualFlatNodeNormalization_conductor_eq_branchOrigins K T).symm

end Nodal

end WP.AlgebraicGeometry.MarkedCurves
