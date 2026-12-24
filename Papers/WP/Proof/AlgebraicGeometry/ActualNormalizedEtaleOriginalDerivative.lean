import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedEtaleLocalizedCanonical

/-! Read the actual affine branch comparison on derivatives of the
literal original affine curve functions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K T : Type) [Field K] [CommRing T] [Algebra (CoordinateRing K) T]
  [Algebra.Etale (CoordinateRing K) T] (r : Bool)
private abbrev W := actualEtaleNodePolynomialBranchRing K T r
private abbrev a :=
  let _ := actualEtaleNodePolynomialBranchAlgebra K T r
  algebraMap (Polynomial K) (W K T r) Polynomial.X

variable {A : Type} [CommRing A] [Algebra K A] [Algebra A T] [Algebra.Etale A T]
  (hTower : let _ := actualEtaleNodeGroundAlgebra K T; IsScalarTower K A T)
  (L : ActualRelativeAffineCanonicalLine K A)
  (S : Type) [CommRing S] [Algebra (W K T r) S] [Algebra.Etale (W K T r) S] [Algebra K S]
  (hS : let _ := actualEtaleNodeBranchGroundAlgebra K T r; IsScalarTower K (W K T r) S)

set_option maxRecDepth 2600 in
set_option maxHeartbeats 1200000 in
-- Keep the original derivation and its literal field extension through both genuine étale charts.
/-- At the actual extended conductor generator, the comparison reads
the derivative of an original affine function multiplied by the
exact original branch coordinate transported to the affine refinement. -/
theorem actualNormalizedEtaleLocalizedCanonicalIso_originalDerivation (x : A) :
    let _ := actualEtaleNodeBranchChartAlgebra K T r
    let s := algebraMap (W K T r) S (a K T r)
    actualNormalizedEtaleLocalizedCanonicalIso K T r hTower L S hS
      ((1 : S) ⊗ₜ[W K T r] ((1 : W K T r) ⊗ₜ[T] ((1 : T) ⊗ₜ[A] L.fundamental (D K A x))))
      (⟨s, Ideal.subset_span (Set.mem_singleton _)⟩ : Ideal.span {s}) =
      s • D K S (algebraMap (W K T r) S (algebraMap T (W K T r) (algebraMap A T x))) := by
  let _ := actualEtaleNodeGroundAlgebra K T
  let _ := actualEtaleNodeBranchChartAlgebra K T r
  let _ := actualEtaleNodeBranchGroundAlgebra K T r
  let _ := actualEtaleNodeBranchOverGround K T r
  let _ := hTower
  let _ := hS
  let B := W K T r
  let s := algebraMap B S (a K T r)
  let ω := D K T (algebraMap A T x)
  have hF : L.extensionFundamental (T := T) ω = (1 : T) ⊗ₜ[A] L.fundamental (D K A x) := by
    change (AlgebraTensorModule.lTensor T T L.fundamental)
      ((tensorKaehlerEquivOfFormallyEtale K A T).symm (D K T (algebraMap A T x))) = _
    rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, AlgebraTensorModule.lTensor_tmul]
  have hD : actualNormalizedNodeBranchDifferentialMap K T r ω =
      D K B (algebraMap T B (algebraMap A T x)) := by
    rw [actualNormalizedNodeBranchDifferentialMap]
    change ((D K B).compAlgebraMap T).liftKaehlerDifferential (D K T (algebraMap A T x)) = _
    rw [Derivation.liftKaehlerDifferential_comp_D]
    rfl
  have hS' : tensorKaehlerEquivOfFormallyEtale K B S
      ((1 : S) ⊗ₜ[B] actualNormalizedNodeBranchDifferentialMap K T r ω) =
        D K S (algebraMap B S (algebraMap T B (algebraMap A T x))) := by
    let z := algebraMap T B (algebraMap A T x)
    have hh := tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap K B S z
    change tensorKaehlerEquivOfFormallyEtale K B S ((1 : S) ⊗ₜ[B] _) = _
    rw [hD, ← hh, LinearEquiv.apply_symm_apply]
  have H := actualNormalizedEtaleLocalizedCanonicalIso_fundamental K T r hTower L S hS ω
  change actualNormalizedEtaleLocalizedCanonicalIso K T r hTower L S hS
    ((1 : S) ⊗ₜ[B] ((1 : B) ⊗ₜ[T] L.extensionFundamental (T := T) ω))
    (⟨s, Ideal.subset_span (Set.mem_singleton _)⟩ : Ideal.span {s}) =
      s • tensorKaehlerEquivOfFormallyEtale K B S
        ((1 : S) ⊗ₜ[B] actualNormalizedNodeBranchDifferentialMap K T r ω) at H
  rw [hF] at H
  exact H.trans (congrArg (fun z ↦ s • z) hS')

end WP.AlgebraicGeometry.MarkedCurves
