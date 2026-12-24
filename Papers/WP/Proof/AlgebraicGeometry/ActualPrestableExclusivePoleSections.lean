import Papers.WP.Proof.AlgebraicGeometry.ActualExclusivePoleCech
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestablePoleCorrection
import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleCech

/-! Prescribing the leading terms of poles on an original prestable curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite TensorProduct
open WP.Geometry.Prestable WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n m : ℕ}
  (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
  (U : Fin m → F.curve.Opens) (B : F.curve.Opens) (hOff : ∀ i j, i ≠ j → U i ⊓ U j ≤ B)

private abbrev M := (affineGroundModuleSheafFunctor F.projection).obj
  (SheafOfModules.unit F.curve.ringCatSheaf)
private abbrev C := actualPrestablePoleCech F U
private abbrev P := ActualExclusivePoleParts (M F) U B
private def poleValue (z : P F U B) (j : Fin m) : Γ(F.curve, U j ⊓ B) := z j
private abbrev Z := actualExclusivePoleOrderedCycle (M F) U B hOff

variable (w : (Fin g → R) →ₗ[R] P F U B)

/-- The coefficient map is built from the principal parts on the original punctured charts. -/
def actualExclusivePoleDirections : (Fin g → R) →ₗ[R] (C F U).X 1 :=
  (LinearMap.ker ((C F U).d 1 2).hom).subtype.comp ((Z F U B hOff).comp w)

theorem actualExclusivePoleDirections_cycle (v : Fin g → R) :
    ((C F U).d 1 2).hom (actualExclusivePoleDirections F U B hOff w v) = 0 :=
  (Z F U B hOff (w v)).property

variable [Algebra ℚ R] [IsLocalRing R] [IsNoetherianRing R]
  (s : Spec (CommRingCat.of R) ⟶ F.curve) (hs : s ≫ F.projection = 𝟙 _)
  (K : Type) [Field K] [Algebra R K] [Algebra (IsLocalRing.ResidueField R) K]
  [IsScalarTower R (IsLocalRing.ResidueField R) K]

private abbrev independent := Function.Injective (actualPoleScalarClassMap (C F U) K
  (actualExclusivePoleDirections F U B hOff w) (actualExclusivePoleDirections_cycle F U B hOff w))

include hs

set_option maxHeartbeats 1300000 in
-- The punctured section uses a full cochain obtained from the ordered boundary.
/-- Correct arbitrary prescribed polar expressions by the g selected principal parts.
The resulting function is a section of the original structure sheaf on the complement. -/
theorem exists_actualPrestableExclusivePoleSections (hU : iSup U = ⊤)
    (hAff : ∀ j, IsAffineOpen (U j)) (hind : independent F U B hOff w K) (y : P F U B) :
    ∃ (v : Fin g → R) (f : Γ(F.curve, B)), ∀ j, ∃ a : Γ(F.curve, U j),
      actualPoleRestrict (show U j ⊓ B ≤ B from inf_le_right) f =
        actualPoleRestrict (show U j ⊓ B ≤ U j from inf_le_left) a +
          (poleValue F U B y j - poleValue F U B (w v) j) := by
  let c := actualExclusivePoleDirections F U B hOff w
  let z := Z F U B hOff
  obtain ⟨_, _, h⟩ := exists_actualPrestablePoleCorrection F U hU hAff c
    (actualExclusivePoleDirections_cycle F U B hOff w) s hs K hind
  obtain ⟨x, v, hx, _⟩ := h (z y).val (z y).property 0
  have hbound : (z (y - w v)).val ∈ LinearMap.range ((C F U).d 0 1).hom := by
    refine ⟨x, ?_⟩
    rw [map_sub]
    exact eq_sub_iff_add_eq.mpr hx
  obtain ⟨f, hf⟩ := exists_actualExclusivePoleSections (M F) U B hOff hU (y - w v) hbound
  exact ⟨v, f, hf⟩

set_option maxHeartbeats 1600000 in
-- Clearing the square of each local equation preserves the prescribed leading coefficient.
/-- A correction by simple poles leaves a double pole of leading coefficient one
at every point of the original support, including when the genus is zero. -/
theorem exists_actualPrestableSimultaneousDoublePoles
    (hU : iSup U = ⊤) (hAff : ∀ j, IsAffineOpen (U j)) (hind : independent F U B hOff w K)
    (t : ∀ j, Γ(F.curve, U j)) (hBasic : ∀ j, F.curve.basicOpen (t j) = U j ⊓ B)
    (hsimple : ∀ v j, ∃ a : Γ(F.curve, U j),
      actualPoleRestrict (show U j ⊓ B ≤ U j from inf_le_left) (t j) * poleValue F U B (w v) j =
        actualPoleRestrict inf_le_left a) :
    ∃ f : Γ(F.curve, B), ∀ j, ∃ a : Γ(F.curve, U j),
      actualPoleRestrict (show U j ⊓ B ≤ U j from inf_le_left) (t j) ^ 2 *
        actualPoleRestrict inf_le_right f = actualPoleRestrict inf_le_left (1 + t j * a) := by
  let r (j : Fin m) : Γ(F.curve, U j) ⟶ Γ(F.curve, U j ⊓ B) := actualPoleRestrict inf_le_left
  have hu (j : Fin m) : IsUnit (r j (t j)) := by
    change IsUnit (actualPoleRestrict (show U j ⊓ B ≤ U j from inf_le_left) (t j))
    rw [← actualPoleRestrict_comp (hBasic j).ge (F.curve.basicOpen_le (t j))]
    exact (F.curve.toRingedSpace.isUnit_res_basicOpen (t j)).map
      (actualPoleRestrict (hBasic j).ge).hom
  let y : P F U B := fun j => (↑(hu j).unit⁻¹ : Γ(F.curve, U j ⊓ B)) ^ 2
  obtain ⟨v, f, hf⟩ :=
    exists_actualPrestableExclusivePoleSections F U B hOff w s hs K hU hAff hind y
  refine ⟨f, fun j => ?_⟩
  obtain ⟨a, ha⟩ := hf j
  obtain ⟨b, hb⟩ := hsimple v j
  have hy : r j (t j) ^ 2 * poleValue F U B y j = 1 := by
    change r j (t j) ^ 2 * (↑(hu j).unit⁻¹ : Γ(F.curve, U j ⊓ B)) ^ 2 = 1
    rw [← mul_pow, (hu j).mul_val_inv, one_pow]
  change r j (t j) * poleValue F U B (w v) j = r j b at hb
  refine ⟨t j * a - b, ?_⟩
  change r j (t j) ^ 2 * actualPoleRestrict inf_le_right f = r j (1 + t j * (t j * a - b))
  rw [ha, mul_add, mul_sub, hy]
  change r j (t j) ^ 2 * r j a + (1 - r j (t j) ^ 2 * poleValue F U B (w v) j) = _
  rw [pow_two, mul_assoc, mul_assoc, hb, map_add, map_one, map_mul, map_sub, map_mul, mul_sub]
  abel

end WP.AlgebraicGeometry.MarkedCurves
