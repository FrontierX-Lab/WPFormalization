import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningRetainedCuspClassification
import Papers.WP.Proof.Local.CoreEndsDictionary.PeripheralLift

/-! The retained original peripheral labels inject into the actual
positive surface's unoriented primitive parabolic classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.CoreEndsDictionary
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

private def openingCuspDeckEquiv {t : FiniteTree} (R : FiniteRealization t)
    (d : ℝ) (hd : 0 ≤ d) :
    Deck (openingOldReference R).val ≃* (openingFoldCoherentLift R.geometry.atlas d hd).group :=
  (openingDeckMarking R.geometry.atlas (H:=R.geometry.holonomy) d hd).trans
    (openingFoldCoherentLift R.geometry.atlas d hd).equivalence.symm

/-- The actual coherent matrix representative of a retained original
label is still primitive and parabolic. -/
def actualOpeningRetainedPrimitive (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (d : ℝ) (hd : 0 ≤ d) (i : Fin (t.val.1.numLeaves+1)) :
    primitiveParabolics (openingFoldCoherentLift R.geometry.atlas d hd).group := by
  let e := openingCuspDeckEquiv R d hd
  let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd
  let l := openingFoldCoherentLift R.geometry.atlas d hd
  let g := R.cusps.peripheral.generator i.succ
  let p := e g
  have hp := R.cusps.peripheral.primitive i.succ
  have hp0 : p ≠ 1 := by
    intro h
    exact hp.1 (e.injective (by simpa only [map_one] using h))
  have hPrim : ∀ b : l.group, ∀ m : ℕ, 2 ≤ m → b^m ≠ p := by
    intro b m hm hEq
    apply hp.2 (e.symm b) m hm
    simpa only [map_pow,e.symm_apply_apply,p] using congrArg e.symm hEq
  refine ⟨p,hp0,?_,hPrim⟩
  apply (lift_parabolic_iff Γ l p hp0).mp
  change IsParabolicPSL (l.equivalence (l.equivalence.symm
    (openingDeckMarking R.geometry.atlas (H:=R.geometry.holonomy) d hd g)) : PSL2)
  rw [MulEquiv.apply_symm_apply]
  exact actual_opening_retained_label_parabolic t R d hd i.succ i.succ_ne_zero

/-- The actual positive cusp assigned to a retained original label. -/
def actualOpeningRetainedCuspClass (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (d : ℝ) (hd : 0 ≤ d) (i : Fin (t.val.1.numLeaves+1)) :
    ParabolicCuspClass (openingFoldCoherentLift R.geometry.atlas d hd).group :=
  Quotient.mk _ (actualOpeningRetainedPrimitive t R d hd i)

/-- All original retained labels stay mutually distinct in the real
positive parabolic catalogue, even after word conjugacy and inversion. -/
theorem actual_opening_retained_cusp_classes_injective (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (d : ℝ) (hd : 0 ≤ d) :
    Function.Injective (actualOpeningRetainedCuspClass t R d hd) := by
  let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd
  let l := openingFoldCoherentLift R.geometry.atlas d hd
  let : DiscreteTopology l.group := WP.V5.Stage1.CoherentLift.lift_discrete (Deck Γ) l
  let : IsCancelSMul (Deck Γ) ℍ := WP.V5.Stage1.CoherentLift.native_free_of_torsionFree _ Γ.property.2
  let : IsCancelSMul l.group ℍ := WP.V5.Stage1.CoherentLift.lift_free (Deck Γ) l
  let e := openingCuspDeckEquiv R d hd
  intro i j hEq
  by_contra hNe
  have hij : i.succ ≠ j.succ := fun h => hNe (Fin.succ_injective _ h)
  apply R.cusps.peripheral.distinct i.succ j.succ hij
  obtain ⟨b,hb | hb⟩ := (parabolicCuspClass_eq_iff l.group
    (actualOpeningRetainedPrimitive t R d hd i)
    (actualOpeningRetainedPrimitive t R d hd j)).mp hEq
  · refine ⟨e.symm b,Or.inl ?_⟩
    dsimp only [actualOpeningRetainedPrimitive] at hb
    change e (R.cusps.peripheral.generator j.succ) =
      b * e (R.cusps.peripheral.generator i.succ) * b⁻¹ at hb
    simpa only [map_mul,map_inv,e.symm_apply_apply] using congrArg e.symm hb
  · refine ⟨e.symm b,Or.inr ?_⟩
    dsimp only [actualOpeningRetainedPrimitive] at hb
    change e (R.cusps.peripheral.generator j.succ) =
      b * (e (R.cusps.peripheral.generator i.succ))⁻¹ * b⁻¹ at hb
    simpa only [map_mul,map_inv,e.symm_apply_apply] using congrArg e.symm hb

end WP.V5.Brownian.BC.OpeningHead
