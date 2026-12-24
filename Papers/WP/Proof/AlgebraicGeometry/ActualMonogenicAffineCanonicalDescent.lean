import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicAffineNodeCechFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeAdjunctionFundamentalDescent
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-! The genuine finite dual is the actual recovered canonical
coefficient module on the original monic affine scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry

section UnitInvariant

variable (A C : Type) [CommRing A] [CommRing C] [Algebra A C] [Module.FaithfullyFlat A C]

private abbrev unitInvariant :=
  LinearMap.ker (affineCechInvariantDifference (1 : (C ⊗[A] C)ˣ))

/-- The literal invariant section module of the unit transition is the
original affine ground ring. -/
def actualAffineUnitInvariantFrame : A ≃ₗ[A] unitInvariant A C := by
  let l : C →ₐ[A] C ⊗[A] C := Algebra.TensorProduct.includeLeft (R := A) (S := A)
  let s : C →ₐ[A] C ⊗[A] C := Algebra.TensorProduct.includeRight (R := A)
  let f := (Algebra.linearMap A C).codRestrict (unitInvariant A C) fun x => by
    change l (algebraMap A C x) * 1 - s (algebraMap A C x) = 0
    rw [l.commutes, s.commutes, mul_one, sub_self]
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact FaithfulSMul.algebraMap_injective A C (congrArg Subtype.val h)
  · intro y
    have hy : l y.val = s y.val := by
      have h : l y.val * 1 - s y.val = 0 := y.property
      rwa [mul_one, sub_eq_zero] at h
    let yy : (CommRingCat.equalizerFork
      (CommRingCat.pushoutCocone A C C).inl (CommRingCat.pushoutCocone A C C).inr).pt :=
      ⟨y.val, hy⟩
    obtain ⟨x, hx⟩ :=
      (Algebra.codRestrictEqLocusPushoutCocone.bijective_of_faithfullyFlat A C).surjective yy
    have hx' := congrArg (fun z => z.val) hx
    exact ⟨x, Subtype.ext hx'⟩

/-- The invariant frame is the literal original scalar on the cover. -/
theorem actualAffineUnitInvariantFrame_apply (x : A) :
    (actualAffineUnitInvariantFrame A C x : C) = algebraMap A C x := rfl

end UnitInvariant

variable {K : Type} [Field K] {r : K[X]}

private abbrev A (r : K[X]) := Localization.Away r
private abbrev P (r : K[X]) := Polynomial (A r)
private abbrev B {r : K[X]} (p : P r) := AdjoinRoot p
private abbrev M {r : K[X]} (p : P r) := Module.Dual (A r) (B p)

variable {p : P r} (hr : r ≠ 0) (hp : p.Monic)

private def baseDualFrame :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    B p ≃ₗ[B p] M p := by
  let : IsDomain (A r) := IsLocalization.Away.isDomain _ hr
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  exact actualMonogenicChartDualFrame hp (AlgEquiv.refl : B p ≃ₐ[A r] B p)

/-- The actual monic fundamental differential on the literal affine
ground takes values in the genuine finite dual. -/
def actualMonogenicAffineFundamentalDifferential :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    Ω[B p⁄K] →ₗ[B p] M p := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  exact (baseDualFrame hr hp).toLinearMap.comp
    (actualMonogenicEtaleFundamentalCoefficient hr hp (B p))

variable (C : Type) [CommRing C] [Algebra K C] [Algebra (B p) C] [IsScalarTower K (B p) C]
  [Algebra.Etale (B p) C] [Module.FaithfullyFlat (B p) C]

set_option maxRecDepth 3500 in
omit [Module.FaithfullyFlat (B p) C] in
private theorem coefficient_baseChange_D (a : B p) :
    algebraMap (B p) C (actualMonogenicEtaleFundamentalCoefficient hr hp (B p) (D K (B p) a)) =
      actualMonogenicEtaleFundamentalCoefficient hr hp C (D K C (algebraMap (B p) C a)) := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  let f := actualMonogenicEtaleDualFrame hr hp (B p)
  let g := actualMonogenicEtaleDualFrame hr hp C
  let x := actualMonogenicEtaleFundamentalCoefficient hr hp (B p) (D K (B p) a)
  let μ := actualMonogenicEtaleFundamentalDifferential hr hp (B p)
  let ν := actualMonogenicEtaleFundamentalDifferential hr hp C
  have hBase := DFunLike.congr_fun
    (actualMonogenicEtaleFundamentalDifferential_baseChange hr hp (B p) C)
    ((1 : C) ⊗ₜ[B p] D K (B p) a)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.AlgebraTensorModule.lTensor_tmul,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D] at hBase
  have hCoef : f x = μ (D K (B p) a) := f.apply_symm_apply _
  apply g.injective
  change g (algebraMap (B p) C x) = g (g.symm (ν (D K C (algebraMap (B p) C a))))
  rw [LinearEquiv.apply_symm_apply]
  rw [← hBase, ← hCoef, actualMonogenicEtaleDualFrame_baseChange, one_smul]

variable {R : Type} [CommRing R]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2100000 in
-- Identify the actual invariant cover coefficient for every original universal derivative.
/-- On the original affine monic ground, the genuine recovered node
line identifies with the finite dual preserving the original
fundamental differential, after effective faithfully flat descent. -/
theorem exists_actualMonogenicAffineCanonicalNodeComparison
    (c : ActualAffineRelativeNodeChartMaps K R C)
    (hReg : IsRegular (AdjoinRoot.mk p p.derivative)) :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    ∃ e : recoveredAffineLineOfCechUnit (actualEtaleNodeAdjunctionCechUnit (A := B p) c)
        (actualEtaleNodeAdjunctionCechUnit_diag c) (actualEtaleNodeAdjunctionCechUnit_cocycle c)
          ≃ₗ[B p] M p,
      e.toLinearMap.comp (actualEtaleNodeAdjunctionFundamental_descended c) =
        actualMonogenicAffineFundamentalDifferential hr hp := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  let u := actualEtaleNodeAdjunctionCechUnit (A := B p) c
  let hd := actualEtaleNodeAdjunctionCechUnit_diag (A := B p) c
  let ht := actualEtaleNodeAdjunctionCechUnit_cocycle (A := B p) c
  obtain ⟨v, hv, hFrame⟩ := exists_actualMonogenicAffineNodeCechFrame hr hp C c hReg
  have hFrame' :
      (u : C ⊗[B p] C) * Algebra.TensorProduct.includeRight (R := B p) (v : C) =
        Algebra.TensorProduct.includeLeft (R := B p) (S := B p) (v : C) *
          ((1 : (C ⊗[B p] C)ˣ) : C ⊗[B p] C) := by simpa only [Units.val_one, mul_one] using hFrame
  let i := recoveredAffineLineOfCechUnit_invariantKernel u hd ht
  let j := affineCechInvariantKernel_changeFrame u 1 v hFrame'
  let k := actualAffineUnitInvariantFrame (B p) C
  let f := baseDualFrame hr hp
  refine ⟨i ≪≫ₗ j ≪≫ₗ k.symm ≪≫ₗ f, ?_⟩
  apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation K (B p))
  intro a
  change f ((i ≪≫ₗ j ≪≫ₗ k.symm) (actualEtaleNodeAdjunctionFundamental_descended c
    (D K (B p) a))) =
      f (actualMonogenicEtaleFundamentalCoefficient hr hp (B p) (D K (B p) a))
  apply congrArg f
  apply (FaithfulSMul.algebraMap_injective (B p) C)
  rw [coefficient_baseChange_D hr hp C, ← actualAffineUnitInvariantFrame_apply]
  dsimp only [LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply]
  change (j (i (actualEtaleNodeAdjunctionFundamental_descended c (D K (B p) a))) : C) = _
  rw [show i (actualEtaleNodeAdjunctionFundamental_descended c (D K (B p) a)) =
      actualEtaleNodeAdjunctionFundamental_invariant c (D K (B p) a) from
    i.apply_symm_apply _]
  rw [show (j (actualEtaleNodeAdjunctionFundamental_invariant c (D K (B p) a)) : C) =
      (actualEtaleNodeAdjunctionFundamental_invariant c (D K (B p) a) : C) * (v : C) from rfl,
    hv, mul_comm (v : C)]
  congr 1
  let θ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (B p) C
  change actualAffineNodeDifferentialFrame c (θ ((1 : C) ⊗ₜ[B p] D K (B p) a)) = _
  congr 1
  apply θ.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap _ _ _ _).symm

end WP.AlgebraicGeometry
