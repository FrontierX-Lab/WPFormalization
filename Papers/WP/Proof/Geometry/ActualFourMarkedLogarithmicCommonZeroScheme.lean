import Papers.WP.Proof.Geometry.ActualFourMarkedLogCutCover
import Papers.WP.Proof.Geometry.ActualFourMarkedLogCutEquations

/-! The scheme cut out by the two original logarithmic section equations
on the nine actual affine opens is the original rational node scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.GlobalFourMarked WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt
open WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

/-- The closed ideal on the actual affine chart is the quotient by the two
original section coefficients. -/
def originalFourMarkedLogarithmicLocalZeroIdeal (i j : Fin 3) :
    (Spec (nativeRing K j)).IdealSheafData :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {
    originalLogCutCoefficient K i j false, originalLogCutCoefficient K i j true})))).ker

theorem originalFourMarkedLogarithmicLocalZeroIdeal_eq (i j : Fin 3) :
    originalFourMarkedLogarithmicLocalZeroIdeal K i j =
      (globalFourMarkedLogNode K).ker.comap (originalLogCutChart K i j) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [originalFourMarkedLogarithmicLocalZeroIdeal, specMap_kernel_top]
  change (RingHom.ker (Ideal.Quotient.mk _)).comap (Scheme.ΓSpecIso (nativeRing K j)).hom.hom = _
  rw [Ideal.mk_ker, originalLogNode_globalIdeal_chart_coefficients]

/-- The common zero ideal is the intersection of the direct images of the
actual local quotient ideals along all original affine open immersions. -/
def originalFourMarkedLogarithmicCommonZeroIdeal : (Total K).IdealSheafData :=
  ⨅ a : Fin 3 × Fin 3,
    (originalFourMarkedLogarithmicLocalZeroIdeal K a.1 a.2).map (originalLogCutChart K a.1 a.2)

/-- The sheaf ideal cut out by the two original sections is the kernel of
the original global node immersion. -/
theorem originalFourMarkedLogarithmicCommonZeroIdeal_eq :
    originalFourMarkedLogarithmicCommonZeroIdeal K = (globalFourMarkedLogNode K).ker := by
  let I := originalFourMarkedLogarithmicCommonZeroIdeal K
  let J := (globalFourMarkedLogNode K).ker
  apply le_antisymm
  · apply Scheme.IdealSheafData.le_of_iSup_eq_top (originalLogCutAffine K)
      (originalLogCutAffine_cover K)
    intro a
    let j := originalLogCutChart K a.1 a.2
    let U := originalLogCutAffine K a
    let V : (Spec (nativeRing K a.2)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    let e := ((j.appIso V).inv).hom
    have he : Function.Surjective e := (ConcreteCategory.bijective_of_isIso (j.appIso V).inv).2
    have hj : I.comap j ≤ originalFourMarkedLogarithmicLocalZeroIdeal K a.1 a.2 :=
      Scheme.IdealSheafData.le_map_iff_comap_le.mp
        (iInf_le (fun b : Fin 3 × Fin 3 =>
          (originalFourMarkedLogarithmicLocalZeroIdeal K b.1 b.2).map
            (originalLogCutChart K b.1 b.2)) a)
    rw [originalFourMarkedLogarithmicLocalZeroIdeal_eq K a.1 a.2] at hj
    have hV : (I.comap j).ideal V ≤ (J.comap j).ideal V := hj V
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I j V,
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J j V] at hV
    exact (Ideal.comap_le_comap_iff_of_surjective e he (I.ideal U) (J.ideal U)).mp hV
  · apply le_iInf
    intro a
    rw [originalFourMarkedLogarithmicLocalZeroIdeal_eq K a.1 a.2]
    exact Scheme.IdealSheafData.le_map_comap J (originalLogCutChart K a.1 a.2)

/-- The actual common zero scheme is the original residue field via its
genuine closed nodal immersion. -/
def originalFourMarkedLogarithmicCommonZeroIso : Spec (CommRingCat.of K) ≅
    (originalFourMarkedLogarithmicCommonZeroIdeal K).subscheme :=
  asIso (globalFourMarkedLogNode K).toImage ≪≫
    eqToIso (congrArg Scheme.IdealSheafData.subscheme
      (originalFourMarkedLogarithmicCommonZeroIdeal_eq K).symm)

/-- The closed common zero scheme is included by the very same original
nodal map. -/
theorem originalFourMarkedLogarithmicCommonZeroIso_original :
    (originalFourMarkedLogarithmicCommonZeroIso K).hom ≫
      (originalFourMarkedLogarithmicCommonZeroIdeal K).subschemeι = globalFourMarkedLogNode K := by
  have hTransfer (I J : (Total K).IdealSheafData) (h : I = J) :
      (eqToIso (congrArg Scheme.IdealSheafData.subscheme h)).hom ≫ J.subschemeι = I.subschemeι := by
    subst J
    simp
  let f := globalFourMarkedLogNode K
  let J := originalFourMarkedLogarithmicCommonZeroIdeal K
  let h : f.ker = J := (originalFourMarkedLogarithmicCommonZeroIdeal_eq K).symm
  let e := eqToIso (congrArg Scheme.IdealSheafData.subscheme h)
  have hE : e.hom ≫ J.subschemeι = f.imageι := hTransfer f.ker J h
  change (f.toImage ≫ e.hom) ≫ J.subschemeι = f
  exact (Category.assoc f.toImage e.hom J.subschemeι).trans
    ((congrArg (f.toImage ≫ ·) hE).trans f.toImage_imageι)

/-- The actual common zero lies above the original zero parameter of the
compactified four-marked base. -/
theorem originalFourMarkedLogarithmicCommonZeroIso_projection :
    (originalFourMarkedLogarithmicCommonZeroIso K).hom ≫
      (originalFourMarkedLogarithmicCommonZeroIdeal K).subschemeι ≫ projection K =
      affinePoint K 0 := by
  rw [← Category.assoc, originalFourMarkedLogarithmicCommonZeroIso_original,
    globalFourMarkedLogNode_projection]

end WP.Geometry.GlobalConormal
