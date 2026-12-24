import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGenericNodeEtale
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceNodeGeneric

/-! Geometric quadratic windows satisfy the generic local trace hypothesis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped TensorProduct nonZeroDivisors
open IsLocalRing StableBranchCover WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents
open Polynomial WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing NodeLaurent

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {C N T : Scheme.{0}} {p : T ⟶ Spec (CommRingCat.of R)}
    {i : C ⟶ N} {j : N ⟶ T}
    {q : C ⟶ Spec (CommRingCat.of K)} {f : C ⟶ projectiveLine K}
    {u : projectiveLine K ⟶ T}

local notation "η" => Spec.algebraMap R K
local notation "π" => lineStructureMorphism K

variable [IsFractionRing R K] [IsDomain R] [ValuationRing R] {x : T} {d : R}

local instance nodeAction {V : Type} [CommRing V] {c : V} : Algebra V[X] (NodeRing V c) :=
  (quadraticCoordinate c).toRingHom.toAlgebra

local instance (priority := high) nodeSmul {V : Type} [CommRing V] {c : V} :
    SMul V[X] (NodeRing V c) := nodeAction.toSMul

local notation "A₀" D:max => Localization.Away (Disc.s D)
local notation "H₀" D:max => Localization.Away ((quadraticCoordinate d) (Disc.s D))

set_option maxHeartbeats 2400000 in
-- The two scalar towers on the localized coordinate ring must use the same quadratic parameter.
theorem Disc.node_generic (D : Disc p x (quadraticCoordinate d)) (J : Boundary K)
    (hY : IsPullback u (π) p (η)) (hX : IsPullback i q (j ≫ p) (η))
    (he : i ≫ j = f ≫ u) (hf : f ≫ π = q) (het : Etale (f ∣_ J.complement))
    (b : Fin J.size → (Spec (CommRingCat.of R) ⟶ T))
    (hb : ∀ l, J.marks l ≫ u = η ≫ b l)
    {B : Type} [CommRing B] [Algebra (A₀ D) (H₀ D)] [IsScalarTower R[X] (A₀ D) (H₀ D)]
    [Algebra (H₀ D) B] [Algebra (A₀ D) B] [Algebra (NodeRing R d) B]
    [IsScalarTower (NodeRing R d) (H₀ D) B] [IsScalarTower (A₀ D) (H₀ D) B]
    {w : Spec (CommRingCat.of B) ⟶ N}
    (hw : IsPullback w (Spec.algebraMap (H₀ D) B) j D.inc)
    (hc : ∀ l, Disjoint (Set.range D.inc) (Set.range (b l))) :
    NodeGeneric d (A₀ D) B := by
  let P := NodeRing R d
  let _ : Algebra R[X] P := nodeAction
  let _ := (inferInstance : Algebra R[X] P).toSMul
  let A := A₀ D
  let H := H₀ D
  let L := Localization (Algebra.algebraMapSubmonoid A R⁰)
  have h₁ : IsScalarTower R R[X] P :=
    IsScalarTower.of_algebraMap_eq fun a => ((quadraticCoordinate d).commutes a).symm
  have h₂ : IsScalarTower R A H := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R P H, IsScalarTower.algebraMap_apply R R[X] P,
      ← IsScalarTower.algebraMap_apply R[X] P H, IsScalarTower.algebraMap_apply R[X] A H,
      IsScalarTower.algebraMap_apply R R[X] A]
  have hL (r : R⁰) : IsUnit (algebraMap A L (algebraMap R A r)) :=
    IsLocalization.map_units L (⟨algebraMap R A r, r, r.property, rfl⟩ :
      Algebra.algebraMapSubmonoid A R⁰)
  obtain ⟨f', ht, hu, h⟩ :=
    node_generic_etale (P := P) J hY hX he hf het b hb hL D.base hw D.s hc
  exact BranchTrace.node_generic_over (P := R[X]) (U := L) D.s D.unit d h

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
