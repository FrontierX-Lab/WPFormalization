import Papers.WP.Proof.AlgebraicGeometry.MarkedStableFamilies
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Reduced

/-! The original geometric fibre supplies the precise field-curve structures used by stability. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ} (F : PointedPrestableFamily S g n)
    {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S)

private abbrev X := pullback F.projection y
private abbrev q := pullback.snd F.projection y

/-- The same original fibre is reduced by the original geometric reducedness. -/
theorem actualPointedPrestableGeometricFibre_isReduced : IsReduced (X F y) := by
  let : GeometricallyReduced F.projection := F.reduced
  exact GeometricallyReduced.geometrically_isReduced y _ _ (IsPullback.of_hasPullback _ _)

/-- The same original fibre is connected by the original geometric connectedness. -/
theorem actualPointedPrestableGeometricFibre_connectedSpace : ConnectedSpace (X F y) := by
  let : GeometricallyConnected F.projection := F.connected
  exact GeometricallyConnected.geometrically_connectedSpace y _ _ (IsPullback.of_hasPullback _ _)

/-- Properness over the original affine field makes the same original fibre Noetherian. -/
theorem actualPointedPrestableGeometricFibre_isNoetherian : IsNoetherian (X F y) := by
  let : IsProper (q F y) := (F.geometricFibres K y).proper
  exact
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (q F y)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (q F y) }

include y in
/-- A field point of the original rational base has characteristic zero. -/
theorem actualPointedPrestableGeometricFibre_charZero
    (r : S ⟶ Spec (CommRingCat.of ℚ)) : CharZero K :=
  charZero_of_injective_ringHom (Spec.preimage (y ≫ r)).hom.injective

/-- The original marks on its Cartesian fibre remain sections of its original projection. -/
theorem actualPointedPrestableGeometricFibre_section (i : Fin n) :
    fibreMarks F y i ≫ q F y = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- The actual normalized-component indexing is obtained from the finite
nonempty set of original fibre components. -/
theorem exists_actualPointedPrestableGeometricFibre_componentEnumeration :
    ∃ d : ℕ, Nonempty (Fin (d + 1) ≃ ↥(irreducibleComponents ↥(X F y))) := by
  classical
  let : IsNoetherian (X F y) := actualPointedPrestableGeometricFibre_isNoetherian F y
  let : ConnectedSpace (X F y) := actualPointedPrestableGeometricFibre_connectedSpace F y
  let I := ↥(irreducibleComponents ↥(X F y))
  let : Finite I := (NoetherianSpace.finite_irreducibleComponents (α := ↥(X F y))).to_subtype
  let : Fintype I := Fintype.ofFinite I
  let x : X F y := Classical.choice inferInstance
  have hNonempty : Nonempty I := by
    obtain ⟨z, hz, _⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      {x} isIrreducible_singleton
    exact ⟨⟨z, hz⟩⟩
  let : Nonempty I := hNonempty
  let d := Fintype.card I - 1
  have hd : d + 1 = Fintype.card I := by
    have hc : 0 < Fintype.card I := Fintype.card_pos
    dsimp only [d]
    omega
  exact ⟨d, ⟨(finCongr hd).trans (Fintype.equivFin I).symm⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
