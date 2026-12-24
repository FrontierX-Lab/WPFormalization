import Papers.WP.Proof.AlgebraicGeometry.ActualBranchPrincipalNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceCurveGeometry
/-! A trace criterion on a basic open of the affine line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Module TensorProduct AlgebraicGeometry WP.Geometry.Prestable Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {A S : Type} [CommRing A] [CommRing S] [Algebra A S] (M : Submonoid A)
    [IsLocalization M S]

variable {D B : Type} [CommRing D] [CommRing B]
    [Algebra A D] [Algebra D B] [Algebra A B] [Algebra S B]
    [IsScalarTower A D B] [IsScalarTower A S B]
    [IsLocalization (Algebra.algebraMapSubmonoid D M) B]

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Algebra K A] [Algebra K[X] A] [IsScalarTower K K[X] A]
    [Algebra K S] [Algebra K D] [Algebra K B]
    [IsScalarTower K A S] [IsScalarTower K A D] [IsScalarTower K S B] [IsScalarTower K D B]
    [IsDomain S] [Nontrivial D] [Module.Finite A D] [Algebra.HasGoingDown A D]
    [_root_.IsReduced D] (ha : Injective (algebraMap A S))
    (ρ : S →ₐ[K] K) {t : S} (hk : ∀ r, ρ r = 0 ↔ ∃ y, t * y = r) (ht : t ≠ 0)

include M ha hk ht

set_option maxHeartbeats 1400000 in
-- All geometric hypotheses on the full normalization follow from the finite projection.
theorem principal_geometry (s : K[X]) [IsLocalization.Away s A] (hs : s ≠ 0)
    (h : (∀ f : Dual S B, ∃ x, ∀ y, Algebra.trace S B (x * y) = t * f y) ∨
      ((∃ q : B, q ^ 2 = (algebraMap S B t) ^ 2 ∧ Clears S q) ∧
        ∀ z : Over ρ B, IntegralCover.TwoBranches
          (RingHom.ker (z.val.comp (IsScalarTower.toAlgHom K D B)).toRingHom)))
    (z : Over ρ B) :
    let p := rational (z.val.comp (IsScalarTower.toAlgHom K D B))
    SmoothAt (Spec.algebraMap K D) p ∨ Nonempty (NodeNeighbourhood (Spec.algebraMap K D) p) := by
  let E := integralClosure D (FractionRing D)
  let _ : IsDomain A := IsLocalization.Away.isDomain A hs
  let _ : IsPrincipalIdealRing A := IntegralCover.principal_line_ring (Submonoid.powers s)
  let _ : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  let _ : Algebra.FiniteType K A := Algebra.FiniteType.trans (S := K[X])
    inferInstance (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers s) A)
  obtain ⟨hf,_,_,_,he,_⟩ := IntegralCover.principal_normalization (R := A) (B := D) s hs
  exact curve_geometry (E := E) M ha ρ hk ht h z

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
