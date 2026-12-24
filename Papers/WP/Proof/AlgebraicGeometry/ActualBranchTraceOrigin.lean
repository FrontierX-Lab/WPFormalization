import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceLiftOrigin
/-! Trace criteria on the local ring above the origin of the residual line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Module TensorProduct AlgebraicGeometry WP.Geometry.Prestable Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace


variable {k U S D H : Type} [Field k] [CommRing U] [CommRing S] [CommRing D] [CommRing H]
    [Algebra k U] [Algebra k S] [Algebra k D] [Algebra k H]
    [Algebra k[X] U] [Algebra k[X] S] [IsScalarTower k k[X] U] [IsScalarTower k k[X] S]
    [Algebra U S] [Algebra U D] [Algebra U H] [Algebra D H] [Algebra S H]
    [IsScalarTower U S H] [IsScalarTower U D H] [IsScalarTower k D H]
    [IsScalarTower k S H] [IsScalarTower k U S] [IsScalarTower k U D] [IsScalarTower k[X] U S]
    [IsLocalization.AtPrime S (centre k)] (s : k[X]) [IsLocalization.Away s U]
    (hs : s ∈ (centre k).primeCompl)

local notation "x₀" => algebraMap k[X] U X
local notation "x₁" => algebraMap k[X] S X

omit [IsScalarTower k k[X] S] [IsLocalization.AtPrime S (centre k)] in
include s in
theorem origin_ext (v : D →ₐ[k] k) (hv : v (algebraMap U D (x₀)) = 0)
    (ρ : S →ₐ[k] k) (hρ : ρ (x₁) = 0) :
    ∀ u, v (algebraMap U D u) = ρ (algebraMap U S u) := by
  have he : v.toRingHom.comp (algebraMap U D) = ρ.toRingHom.comp (algebraMap U S) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    apply Polynomial.ringHom_ext
    · intro a
      change v (algebraMap U D (algebraMap k[X] U (algebraMap k k[X] a))) =
        ρ (algebraMap U S (algebraMap k[X] U (algebraMap k k[X] a)))
      rw [← IsScalarTower.algebraMap_apply k k[X] U,
        ← IsScalarTower.algebraMap_apply k U D, ← IsScalarTower.algebraMap_apply k U S,
        v.commutes,ρ.commutes]
    · change v (algebraMap U D (x₀)) = ρ (algebraMap U S (x₀))
      rw [hv,← IsScalarTower.algebraMap_apply k[X] U S,hρ]
  exact fun u => DFunLike.congr_fun he u

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
