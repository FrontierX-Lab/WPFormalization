import Papers.WP.Proof.AlgebraicGeometry.ActualGroundGlobalSectionsFlatBaseChange
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange

/-! Clearing an actual denominator in a global section over a localized
original affine base, without replacing the original Cartesian family. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 950000 in
-- The denominator acts on the original global-section module after pullback.
/-- Every original global section over a localized affine base is a single
localization denominator times an original global section numerator. -/
theorem actualGroundPullbackTopSections_clearDenominator
    {R K : Type} [CommRing R] [CommRing K] [Algebra R K] (D : Submonoid R) [IsLocalization D K]
    {X Y : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of K)}
    {g : Y ⟶ X} (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    [QuasiCompact q] [IsSeparated q] (M : X.Modules) [M.IsQuasicoherent] (N : Y.Modules)
    (e : (Scheme.Modules.pullback g).obj M ⟶ N) [IsIso e]
    (z : ((affineGroundModuleSheafFunctor p).obj N).obj.obj (op ⊤)) :
    ∃ (d : D) (a : ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤)),
      (algebraMap R K (d : R)) • z = actualGroundPullbackSection q p g H.w M N e ⊤ a := by
  let F := ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤)
  let : Module.Flat R K := IsLocalization.flat K D
  let E := actualGroundPullbackTopSectionsTensorEquiv_of_flat H M N e
  let i := TensorProduct.mk R K F 1
  let : IsLocalizedModule D i := IsLocalization.tensorProduct_isLocalizedModule D K
  obtain ⟨⟨a,d⟩, h⟩ := IsLocalizedModule.surj D i (E.symm z)
  refine ⟨d,a,?_⟩
  have hE := congrArg E h
  change E ((d : R) • E.symm z) = E ((1 : K) ⊗ₜ[R] a) at hE
  rw [← algebraMap_smul K (d : R), map_smul, LinearEquiv.apply_symm_apply] at hE
  change (algebraMap R K (d : R)) • z =
    actualGroundPullbackSectionTensor q p g H.w M N e ⊤ ((1 : K) ⊗ₜ[R] a) at hE
  rwa [actualGroundPullbackSectionTensor_tmul, one_smul] at hE

end WP.AlgebraicGeometry.MarkedCurves
