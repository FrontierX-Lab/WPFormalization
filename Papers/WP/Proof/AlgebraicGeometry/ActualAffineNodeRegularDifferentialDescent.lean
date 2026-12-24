import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicAffineCanonicalDescent

/-! A genuine comparison of the original affine nodal line descends as
soon as one actual differential coefficient is regular on the ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry

variable {K A C R : Type} [CommRing K] [CommRing A] [CommRing C] [CommRing R]
  [Algebra K A] [Algebra K C] [Algebra A C] [IsScalarTower K A C] [Algebra.Etale A C]
  (c : ActualAffineRelativeNodeChartMaps K R C)

variable (f : Ω[A⁄K] →ₗ[A] A) (a₀ : A) (v : Cˣ)

private abbrev Pair := C ⊗[A] C
private abbrev l : C →ₐ[A] Pair (A := A) (C := C) :=
  Algebra.TensorProduct.includeLeft (R := A) (S := A)
private abbrev s : C →ₐ[A] Pair (A := A) (C := C) := Algebra.TensorProduct.includeRight (R := A)
private abbrev U := actualEtaleNodeAdjunctionCechUnit (A := A) c

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1300000 in
-- Evaluate the same literal differential on both original tensor-pair projections.
/-- The original relative node's Čech unit is trivialized by the
genuine cover multiplier if the chosen base differential has a
regular original coefficient. -/
theorem actualAffineNodeCechFrame_of_regularDifferential
    (hReg : IsRegular (f (D K A a₀)))
    (h : algebraMap A C (f (D K A a₀)) =
      (v : C) * actualAffineNodeDifferentialFrame c (D K C (algebraMap A C a₀))) :
    (U (A := A) c : Pair (A := A) (C := C)) * s (v : C) = l (v : C) := by
  let T := Pair (A := A) (C := C)
  let : Algebra.Etale A T := actualEtaleAffineCechPair_etale A C
  let lK := (l (A := A) (C := C)).restrictScalars K
  let sK := (s (A := A) (C := C)).restrictScalars K
  let hl := actualEtaleAlgHom_of_etale (l (A := A) (C := C))
  let hs := actualEtaleAlgHom_of_etale (s (A := A) (C := C))
  let cL := c.refine lK hl
  let cR := c.refine sK hs
  let d := f (D K A a₀)
  let z := D K T (algebraMap A T a₀)
  let bL := actualAffineNodeDifferentialFrame cL z
  let bR := actualAffineNodeDifferentialFrame cR z
  have hL : bL = l (actualAffineNodeDifferentialFrame c (D K C (algebraMap A C a₀))) := by
    have hh := actualAffineNodeDifferentialFrame_refine_D c lK hl (algebraMap A C a₀)
    change actualAffineNodeDifferentialFrame cL (D K T (l (algebraMap A C a₀))) = _ at hh
    rw [AlgHom.commutes] at hh
    exact hh
  have hR : bR = s (actualAffineNodeDifferentialFrame c (D K C (algebraMap A C a₀))) := by
    have hh := actualAffineNodeDifferentialFrame_refine_D c sK hs (algebraMap A C a₀)
    change actualAffineNodeDifferentialFrame cR (D K T (s (algebraMap A C a₀))) = _ at hh
    rw [AlgHom.commutes] at hh
    exact hh
  have hVL : algebraMap A T d = l (v : C) * bL := by
    rw [hL, ← map_mul, ← h, AlgHom.commutes]
  have hVR : algebraMap A T d = s (v : C) * bR := by
    rw [hR, ← map_mul, ← h, AlgHom.commutes]
  have hChange : bR = (U (A := A) c : T) * bL :=
    actualAffineNodeDifferentialFrame_changeFrame cL cR z
  rw [hChange] at hVR
  have hd : IsSMulRegular T d := Module.Flat.isSMulRegular_of_isRegular hReg
  apply hd
  simp only [Algebra.smul_def]
  have hh : ((U (A := A) c : T) * s (v : C)) * bL = l (v : C) * bL := by
    calc
      _ = s (v : C) * ((U (A := A) c : T) * bL) := by ac_rfl
      _ = algebraMap A T d := hVR.symm
      _ = _ := hVL
  calc
    _ = (l (v : C) * bL) * ((U (A := A) c : T) * s (v : C)) := by rw [← hVL]
    _ = l (v : C) * (((U (A := A) c : T) * s (v : C)) * bL) := by ac_rfl
    _ = l (v : C) * (l (v : C) * bL) := by rw [hh]
    _ = _ := by rw [← hVL, mul_comm]

variable [Module.FaithfullyFlat A C]

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1800000 in
-- Descend the genuine comparison by the exact invariant coefficient on each universal derivative.
/-- The actual recovered affine node line is the prescribed framed
line when the cover comparison carries the original fundamental
differential and one ground coefficient is regular. -/
theorem exists_actualAffineCanonicalNodeComparison_of_regularDifferential
    (hReg : IsRegular (f (D K A a₀)))
    (h : ∀ a, algebraMap A C (f (D K A a)) =
      (v : C) * actualAffineNodeDifferentialFrame c (D K C (algebraMap A C a))) :
    ∃ e : recoveredAffineLineOfCechUnit (actualEtaleNodeAdjunctionCechUnit (A := A) c)
        (actualEtaleNodeAdjunctionCechUnit_diag c) (actualEtaleNodeAdjunctionCechUnit_cocycle c)
          ≃ₗ[A] A,
      e.toLinearMap.comp (actualEtaleNodeAdjunctionFundamental_descended c) = f := by
  let u := U (A := A) c
  let hd := actualEtaleNodeAdjunctionCechUnit_diag (A := A) c
  let ht := actualEtaleNodeAdjunctionCechUnit_cocycle (A := A) c
  have hFrame := actualAffineNodeCechFrame_of_regularDifferential c f a₀ v hReg (h a₀)
  have hFrame' : (u : Pair (A := A) (C := C)) * s (v : C) =
      l (v : C) * ((1 : (C ⊗[A] C)ˣ) : C ⊗[A] C) := by
    simpa only [Units.val_one, mul_one] using hFrame
  let i := recoveredAffineLineOfCechUnit_invariantKernel u hd ht
  let j := affineCechInvariantKernel_changeFrame u 1 v hFrame'
  let k := actualAffineUnitInvariantFrame A C
  refine ⟨i ≪≫ₗ j ≪≫ₗ k.symm, ?_⟩
  apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation K A)
  intro a
  apply (FaithfulSMul.algebraMap_injective A C)
  rw [h, ← actualAffineUnitInvariantFrame_apply (A := A) (C := C)]
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply]
  change (j (i (actualEtaleNodeAdjunctionFundamental_descended c (D K A a))) : C) = _
  rw [show i (actualEtaleNodeAdjunctionFundamental_descended c (D K A a)) =
      actualEtaleNodeAdjunctionFundamental_invariant c (D K A a) from i.apply_symm_apply _]
  rw [show (j (actualEtaleNodeAdjunctionFundamental_invariant c (D K A a)) : C) =
      (actualEtaleNodeAdjunctionFundamental_invariant c (D K A a) : C) * (v : C) from rfl,
    mul_comm (v : C)]
  congr 1
  let θ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A C
  change actualAffineNodeDifferentialFrame c (θ ((1 : C) ⊗ₜ[A] D K A a)) = _
  congr 1
  apply θ.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap _ _ _ _).symm

end WP.AlgebraicGeometry
