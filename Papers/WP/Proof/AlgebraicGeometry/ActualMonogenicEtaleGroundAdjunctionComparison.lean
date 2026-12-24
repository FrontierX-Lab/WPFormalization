import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicEtaleNodeComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeRelativeAdjunctionOverlap

/-! The monic finite dual compares with both genuine affine canonical
charts, including original étale changes of the nodal coefficient base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry

variable {K : Type} [Field K] {r : K[X]}

private abbrev A (r : K[X]) := Localization.Away r
private abbrev P (r : K[X]) := Polynomial (A r)
private abbrev B {r : K[X]} (p : P r) := AdjoinRoot p
private abbrev V (C : Type) := Fin 2 → C

variable {p : P r} (hr : r ≠ 0) (hp : p.Monic)
  (C : Type) [CommRing C] [Algebra K C] [Algebra (B p) C] [IsScalarTower K (B p) C]
  [Algebra.Etale (B p) C]

private abbrev qMonic :=
  actualEtaleTwoGeneratorProjection C (actualMonogenicAbsoluteDifferentialProjection p)

private abbrev wMonic :=
  actualEtaleTwoGeneratorRelation C (actualMonogenicAbsoluteDifferentialRelation p)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
-- Compare both normalized differential formulas at the two actual quotient maps.
/-- An actual framed adjunction presentation with its original wedge
formula identifies with the original monic finite dual on the common
étale refinement. -/
theorem exists_actualMonogenicEtaleFramedAdjunctionComparison
    (hReg : IsRegular (AdjoinRoot.mk p p.derivative))
    {L : Type} [AddCommGroup L] [Module C L] (F : C ≃ₗ[C] L)
    (μ : Ω[C⁄K] →ₗ[C] L)
    (Q : V C →ₗ[C] Ω[C⁄K]) (hQ : Function.Surjective Q) (w : V C)
    (hw : Function.Injective (LinearMap.toSpanSingleton C (V C) w))
    (hk : Q.ker = LinearMap.range (LinearMap.toSpanSingleton C (V C) w))
    (hμ : ∀ x, μ (Q x) = F (rankTwoWedge x w)) :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    ∃ e : L ≃ₗ[C] C ⊗[B p] Module.Dual (A r) (B p),
      e.toLinearMap.comp μ = actualMonogenicEtaleFundamentalDifferential hr hp C := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  let M := qMonic (p := p) C
  let v := wMonic (p := p) C
  have hM : Function.Surjective M := actualEtaleTwoGeneratorProjection_surjective C _
    (actualMonogenicAbsoluteDifferentialProjection_surjective p)
  have hv : Function.Injective (LinearMap.toSpanSingleton C (V C) v) :=
    actualEtaleTwoGeneratorRelation_injective C (actualMonogenicAbsoluteDifferentialRelation p)
      (actualMonogenicAbsoluteDifferentialRelation_injective p hReg)
  have hMk : M.ker = LinearMap.range (LinearMap.toSpanSingleton C (V C) v) :=
    actualEtaleTwoGeneratorProjection_ker C _ _
      (actualMonogenicAbsoluteDifferentialProjection_ker p)
  obtain ⟨u, hu⟩ := exists_wedgeComparisonUnit_of_commonCokernel Q M hQ hM w v hw hv hk hMk
  let D := actualMonogenicEtaleDualFrame hr hp C
  let e := F.symm.trans ((LinearEquiv.smulOfUnit u).trans D)
  refine ⟨e, ?_⟩
  apply LinearMap.ext
  intro z
  obtain ⟨a, rfl⟩ := hQ z
  obtain ⟨b, hb⟩ := hM (Q a)
  calc
    _ = e (F (rankTwoWedge a w)) := congrArg e (hμ a)
    _ = D (rankTwoWedge b v) := by
      rw [hu a b hb.symm]
      simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      rfl
    _ = actualMonogenicEtaleFundamentalDifferential hr hp C (M b) :=
      (actualMonogenicEtaleFundamentalDifferential_wedge hr hp C b).symm
    _ = _ := congrArg (actualMonogenicEtaleFundamentalDifferential hr hp C) hb

set_option maxRecDepth 2800 in
/-- On a genuine affine smooth chart with an actual frame of its absolute
differentials, the monic finite dual is the smooth Kähler line. -/
theorem exists_actualMonogenicEtaleSmoothAdjunctionComparison
    (hReg : IsRegular (AdjoinRoot.mk p p.derivative)) (F : C ≃ₗ[C] Ω[C⁄K]) :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    ∃ e : Ω[C⁄K] ≃ₗ[C] C ⊗[B p] Module.Dual (A r) (B p),
      e.toLinearMap = actualMonogenicEtaleFundamentalDifferential hr hp C := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  let Q := F.toLinearMap.comp (LinearMap.proj (R := C) (φ := fun _ : Fin 2 => C) 0)
  let w : V C := ![0, 1]
  have hQ : Function.Surjective Q := by
    intro x
    exact ⟨![F.symm x, 0], F.apply_symm_apply x⟩
  have hw : Function.Injective (LinearMap.toSpanSingleton C (V C) w) := by
    intro a b h
    have hh := congrFun h 1
    change a * 1 = b * 1 at hh
    simpa only [mul_one] using hh
  have hk : Q.ker = LinearMap.range (LinearMap.toSpanSingleton C (V C) w) := by
    ext v
    change F (v 0) = 0 ↔ ∃ t, t • w = v
    rw [map_eq_zero_iff F F.injective]
    constructor
    · intro h
      refine ⟨v 1, ?_⟩
      ext i
      fin_cases i
      · change v 1 * 0 = v 0
        rw [mul_zero, h]
      · change v 1 * 1 = v 1
        rw [mul_one]
    · rintro ⟨t, rfl⟩
      exact mul_zero t
  have hμ (x : V C) : LinearMap.id (R := C) (M := Ω[C⁄K]) (Q x) =
      F (rankTwoWedge x w) := by
    change F (x 0) = F (x 0 * 1 - x 1 * 0)
    rw [mul_one, mul_zero, sub_zero]
  obtain ⟨e, he⟩ := exists_actualMonogenicEtaleFramedAdjunctionComparison hr hp C hReg F
    (LinearMap.id (R := C)) Q hQ w hw hk hμ
  exact ⟨e, (LinearMap.comp_id _).symm.trans he⟩

private abbrev ND (R : Type) [CommRing R] (a : R) := NodeTensor.CoordinateRing R a
private abbrev NE (R : Type) [CommRing R] (a : R) := actualUniversalNodeNativeAdjunction R a

local instance monogenicGroundNodeRing (R : Type) [CommRing R] (a : R) : CommRing (ND R a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing R a))

variable (R : Type) [CommRing R] [Algebra K R] [Algebra R C] [IsScalarTower K R C]
  [Algebra.FormallyEtale K R] (a : R) [Algebra (ND R a) C] [IsScalarTower R (ND R a) C]
  [Algebra.Etale (ND R a) C]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
-- Transport the native nodal formula across the actual étale coefficient map.
/-- On a genuinely étale change of the original nodal coefficient base,
the grounded native node line has the same actual finite dual
comparison, preserving the original absolute fundamental differential. -/
theorem exists_actualMonogenicEtaleGroundNodeComparison
    (hReg : IsRegular (AdjoinRoot.mk p p.derivative)) :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    ∃ e : C ⊗[ND R a] NE R a ≃ₗ[C] C ⊗[B p] Module.Dual (A r) (B p),
      e.toLinearMap.comp (actualEtaleNodeGroundFundamentalDifferential K R C a) =
        actualMonogenicEtaleFundamentalDifferential hr hp C := by
  let := actualUniversalNodeNativeAdjunctionModule R a
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  let θ := actualEtaleCoefficientDifferentialIso K R C
  let Q := actualEtaleNodeGroundDifferentialProjection K R C a
  let w := actualEtaleNodeDifferentialRelation R a C
  let μ := actualEtaleNodeGroundFundamentalDifferential K R C a
  let F := actualEtaleNodeAdjunctionFrame R a C
  have hQ := actualEtaleNodeGroundDifferentialProjection_surjective K R C a
  have hw := actualEtaleNodeDifferentialRelation_injective R a C
  have hk : Q.ker = LinearMap.range (LinearMap.toSpanSingleton C (V C) w) := by
    rw [← actualEtaleNodeDifferentialProjection_ker R a C]
    ext x
    change θ.symm (actualEtaleNodeDifferentialProjection R a C x) = 0 ↔
      actualEtaleNodeDifferentialProjection R a C x = 0
    exact map_eq_zero_iff _ θ.symm.injective
  have hμ (x : V C) : μ (Q x) = F (rankTwoWedge x w) := by
    change actualEtaleNodeFundamentalDifferential R a C
      (θ (θ.symm (actualEtaleNodeDifferentialProjection R a C x))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact actualEtaleNodeFundamentalDifferential_wedge (C := R) (B := C) (a := a) x
  exact exists_actualMonogenicEtaleFramedAdjunctionComparison hr hp C hReg F μ Q hQ w hw hk hμ

end WP.AlgebraicGeometry
