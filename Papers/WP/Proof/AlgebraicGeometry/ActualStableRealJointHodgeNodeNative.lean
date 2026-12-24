import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeResidue
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodalCanonicalNativeFrame

/-! The node correction on the original affine relative canonical module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 2400

open TensorProduct KaehlerDifferential WP.AlgebraicGeometry.MarkedCurves
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.GRR

variable {R A C B : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [Algebra.Etale A B] [Module.FaithfullyFlat A B]
  (L : ActualRelativeAffineCanonicalLine R A) (c : ActualAffineRelativeNodeChartMaps R C B)

def nativeFrame : B ⊗[A] L.coefficientModule ≃ₗ[B] B :=
   (L.extensionCompare (T := B) (.nodal C B c : ActualRelativeAffineCanonicalLine R A)).val.trans
      (actualAffineNodalCanonicalNativeFrame (A := A) c)

theorem nativeFrame_fundamental (ω : Ω[B⁄R]) :
    nativeFrame L c (L.extensionFundamental (T := B) ω) =
      actualAffineNodeDifferentialFrame c ω := by
   have h := DFunLike.congr_fun
     (L.extensionCompare (T := B) (.nodal C B c : ActualRelativeAffineCanonicalLine R A)).property ω
   exact (congrArg (actualAffineNodalCanonicalNativeFrame (A := A) c) h).trans
     (actualAffineNodalCanonicalNativeFrame_fundamental (A := A) c ω)

def residue : B ⊗[A] L.coefficientModule →ₗ[B] B ⧸ singular c :=
  (singular c).mkQ.comp (nativeFrame L c).toLinearMap

theorem residue_surjective : Function.Surjective (residue L c) :=
  (singular c).mkQ_surjective.comp (nativeFrame L c).surjective

theorem native_exact : Function.Exact (L.extensionFundamental (T := B)) (residue L c) := by
  intro b
  change (singular c).mkQ (nativeFrame L c b) = 0 ↔ _
  rw [fundamental_exact c]
  constructor
  · rintro ⟨ω,h⟩
    exact ⟨ω,(nativeFrame L c).injective ((nativeFrame_fundamental L c ω).trans h)⟩
  · rintro ⟨ω,rfl⟩
    exact ⟨ω,(nativeFrame_fundamental L c ω).symm⟩

theorem native_injective (ha : c.smoothing ∈ nonZeroDivisors C) :
    Function.Injective (L.extensionFundamental (T := B)) := fun u v h =>
  chart_injective c ha ((nativeFrame_fundamental L c u).symm.trans
    ((congrArg (nativeFrame L c) h).trans (nativeFrame_fundamental L c v)))

theorem original_injective (ha : c.smoothing ∈ nonZeroDivisors C) :
    Function.Injective L.fundamental := by
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective A B]
  let κ := tensorKaehlerEquivOfFormallyEtale R A B
  intro u v h
  apply κ.injective
  apply native_injective L c ha
  change AlgebraTensorModule.lTensor B B L.fundamental (κ.symm (κ u)) =
    AlgebraTensorModule.lTensor B B L.fundamental (κ.symm (κ v))
  rw [κ.symm_apply_apply,κ.symm_apply_apply]
  exact h

/-- The actual canonical quotient on the original scheme pulls back to the structure
module of the nodal locus, even for a non-regular smoothing parameter. -/
def original_cokernel :
    B ⊗[A] (L.coefficientModule ⧸ LinearMap.range L.fundamental) ≃ₗ[B] B ⧸ singular c := by
  let f := AlgebraTensorModule.lTensor B B L.fundamental
  let g := AlgebraTensorModule.lTensor B B (LinearMap.range L.fundamental).mkQ
  let κ := tensorKaehlerEquivOfFormallyEtale R A B
  have hg : Function.Surjective g :=
    LinearMap.lTensor_surjective B (LinearMap.range L.fundamental).mkQ_surjective
  have hfg : Function.Exact f g :=
    lTensor_exact B (LinearMap.exact_map_mkQ_range L.fundamental)
      (LinearMap.range L.fundamental).mkQ_surjective
  have hr : Function.Exact f (residue L c) := by
    intro b
    rw [native_exact L c]
    constructor
    · rintro ⟨ω,h⟩
      exact ⟨κ.symm ω,h⟩
    · rintro ⟨ω,rfl⟩
      refine ⟨κ ω,?_⟩
      change f (κ.symm (κ ω)) = _
      rw [κ.symm_apply_apply]
  exact (hfg.linearEquivOfSurjective hg).symm.trans
    (hr.linearEquivOfSurjective (residue_surjective L c))

end WP.AlgebraicGeometry.UniversalSmoothing.GRR
