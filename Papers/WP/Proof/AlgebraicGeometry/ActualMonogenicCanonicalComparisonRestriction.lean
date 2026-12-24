import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicAffineCanonicalEtaleRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalLineExtension

/-! The original finite-dual comparison agrees under restrictions
of both genuine affine lines on the actual source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {K : Type} [Field K] {r : K[X]}

private abbrev A (r : K[X]) := Localization.Away r
private abbrev P (r : K[X]) := Polynomial (A r)
private abbrev B {r : K[X]} (p : P r) := AdjoinRoot p
private abbrev M {r : K[X]} (p : P r) := Module.Dual (A r) (B p)

variable {p : P r} (hr : r ≠ 0) (hp : p.Monic)
  (S : Type) [CommRing S] [Algebra K S] [Algebra (B p) S] [IsScalarTower K (B p) S]
  [Algebra.Etale (B p) S]

/-- The original framed affine line carries its canonical comparison
with the genuine monic finite dual. -/
def actualMonogenicAffineCanonicalComparison
    (L : ActualRelativeAffineCanonicalLine K S) (F : S ≃ₗ[S] L.coefficientModule)
    (hReg : IsRegular (AdjoinRoot.mk p p.derivative)) :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    {e : L.coefficientModule ≃ₗ[S] S ⊗[B p] M p //
      e.toLinearMap.comp L.fundamental = actualMonogenicEtaleFundamentalDifferential hr hp S} :=
  ⟨Classical.choose (exists_actualMonogenicAffineCanonicalLineComparison hr hp L F hReg),
    Classical.choose_spec (exists_actualMonogenicAffineCanonicalLineComparison hr hp L F hReg)⟩

variable (T : Type) [CommRing T] [Algebra K T] [Algebra (B p) T] [Algebra S T]
  [IsScalarTower K (B p) T] [IsScalarTower K S T] [IsScalarTower (B p) S T]
  [Algebra.Etale S T] [Algebra.Etale (B p) T]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2100000 in
-- Compare the two maps on the genuine fundamental differential after scalar extension.
/-- Restriction of the original affine canonical comparison is the
actual comparison on the refined source. This identity holds for
any comparisons that preserve the actual fundamental maps. -/
theorem actualMonogenicAffineCanonicalComparison_restrict
    (L : ActualRelativeAffineCanonicalLine K S) :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    ∀ (e : L.coefficientModule ≃ₗ[S] S ⊗[B p] M p)
      (e' : (L.affineRestriction (T := T)).coefficientModule ≃ₗ[T] T ⊗[B p] M p),
      e.toLinearMap.comp L.fundamental = actualMonogenicEtaleFundamentalDifferential hr hp S →
      e'.toLinearMap.comp (L.affineRestriction (T := T)).fundamental =
        actualMonogenicEtaleFundamentalDifferential hr hp T →
      (L.affineRestrictionIso (T := T)).val ≪≫ₗ e' =
        TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T) e ≪≫ₗ
          TensorProduct.AlgebraTensorModule.cancelBaseChange (B p) S T T (M p) := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  intro e e' he he'
  let L' := L.affineRestriction (T := T)
  let eL := L.affineRestrictionIso (T := T)
  let κ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K S T
  let ext := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T) e
  let cancel := TensorProduct.AlgebraTensorModule.cancelBaseChange (B p) S T T (M p)
  let F := actualMonogenicEtaleDualFrame hr hp T
  have h : eL.val.symm ≪≫ₗ ext ≪≫ₗ cancel = e' := by
    apply LinearEquiv.toLinearMap_injective
    apply L'.fundamental_comp_injective F
    apply LinearMap.ext
    intro ω
    obtain ⟨x, rfl⟩ := κ.surjective ω
    have hL := DFunLike.congr_fun eL.property x
    change eL.val (TensorProduct.AlgebraTensorModule.lTensor T T L.fundamental x) =
      L'.fundamental (κ x) at hL
    have hPreserve : ext.toLinearMap.comp
        (TensorProduct.AlgebraTensorModule.lTensor T T L.fundamental) =
      TensorProduct.AlgebraTensorModule.lTensor T T
        (actualMonogenicEtaleFundamentalDifferential hr hp S) := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro t a
      exact congrArg (fun b => t ⊗ₜ[S] b) (DFunLike.congr_fun he a)
    have hM := DFunLike.congr_fun
      (actualMonogenicEtaleFundamentalDifferential_baseChange hr hp S T) x
    change cancel (ext (eL.val.symm (L'.fundamental (κ x)))) = e' (L'.fundamental (κ x))
    rw [← hL, LinearEquiv.symm_apply_apply]
    change cancel ((ext.toLinearMap.comp
      (TensorProduct.AlgebraTensorModule.lTensor T T L.fundamental)) x) = _
    rw [hPreserve, hL]
    exact hM.trans (DFunLike.congr_fun he' (κ x)).symm
  apply LinearEquiv.ext
  intro x
  have hx := DFunLike.congr_fun h (eL.val x)
  change cancel (ext (eL.val.symm (eL.val x))) = e' (eL.val x) at hx
  rw [LinearEquiv.symm_apply_apply] at hx
  exact hx.symm

end WP.AlgebraicGeometry
