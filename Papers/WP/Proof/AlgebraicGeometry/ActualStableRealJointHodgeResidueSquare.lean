import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeNative
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeSign

/-! The square of the residue line is canonically trivial on the actual singular locus. -/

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

variable {E : Type} [CommRing E] (d : ActualAffineRelativeNodeChartMaps R E B)

local notation "M" => B ⊗[A] L.coefficientModule
local notation "J" => singular c
local notation "w" => (c.frameUnit d : B)

theorem nativeFrame_change (u : M) : nativeFrame L d u = w * nativeFrame L c u := by
  have he : (nativeFrame L d).toLinearMap = w • (nativeFrame L c).toLinearMap := by
    apply L.extensionFundamental_comp_injective (LinearEquiv.refl B B)
    apply LinearMap.ext
    intro ω
    change nativeFrame L d (L.extensionFundamental (T := B) ω) =
      w * nativeFrame L c (L.extensionFundamental (T := B) ω)
    rw [nativeFrame_fundamental,nativeFrame_fundamental,
      actualAffineNodeDifferentialFrame_changeFrame c d]
  exact DFunLike.congr_fun he u

theorem residue_product (ha : c.smoothing ∈ nonZeroDivisors C) (u v : M) :
    Ideal.Quotient.mk (J) (nativeFrame L d u) * Ideal.Quotient.mk (J) (nativeFrame L d v) =
      residue L c u * residue L c v := by
  rw [nativeFrame_change L c d,nativeFrame_change L c d,map_mul,map_mul,
    mul_mul_mul_comm,← pow_two,sign_square c d ha,one_mul]
  rfl

theorem residue_radical (u : M) :
    (∀ v : M, residue L c u * residue L c v = 0) ↔
      u ∈ LinearMap.range (L.extensionFundamental (T := B)) := by
  change _ ↔ u ∈ Set.range (L.extensionFundamental (T := B))
  rw [← native_exact L c]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := residue_surjective L c 1
    simpa only [hv,mul_one] using h v
  intro h v
  rw [h,zero_mul]

end WP.AlgebraicGeometry.UniversalSmoothing.GRR
