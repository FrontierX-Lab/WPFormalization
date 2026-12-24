import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFrameMap
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalPowerMap
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralFramedLinePowerHomVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFrameCoordinate

/-! Local power coordinates on an arbitrary subopen of a common chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite
open scoped DirectSum

namespace Coefficients

variable {X : Scheme.{0}} {M N : X.Modules} {ι : Type} (O : ι → X.Opens)

variable (F : Frames M O) (G : Frames N O) (a : M ⟶ N)

local notation "res" => openCoefficientRestriction

theorem value_compatible :
    Compatible O (change O F) (change O G) (value O F G a) := by
  intro i j
  let U := O i ⊓ O j
  let h : U ≤ O j := inf_le_right
  let k : U ≤ O i := inf_le_left
  let s := (actualOpenFrameSections (F j) h).symm 1
  have hs : actualOpenFrameSections (F j) h s = 1 :=
    (actualOpenFrameSections (F j) h).apply_symm_apply _
  have hi : actualOpenFrameSections (F i) k s = change O F i j := by
    rw [actualOpenFrameTransition_sections O F k h, hs, mul_one]
    exact ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) _
  have hj : actualOpenFrameSections (G i) k (a.app U s) =
      change O G i j * actualOpenFrameSections (G j) h (a.app U s) := by
    rw [actualOpenFrameTransition_sections O G k h]
    exact congrArg (· * actualOpenFrameSections (G j) h (a.app U s))
      (ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) _)
  rw [read O F G a k, read O F G a h, hi, hs, mul_one] at hj
  exact hj


abbrev powers (d : ℕ) := bundle O (change O F) d

def powerInFrames (d : ℕ) : powers O F d ⟶ powers O G d :=
  powerSheafMap O (change O F) (change O G) (value O F G a) (value_compatible O F G a) d

variable (d : ℕ) {U : X.Opens} {i : ι} (hi : U ≤ O i)

def powerFrame (hi : U ≤ O i) : Γ(powers O F d,U) ≃ₗ[Γ(X,U)] Γ(X,U) :=
  actualOpenFrameSections (actualFramedLinePower_overFrame M O F d i) hi

theorem powerFrame_app (x : Γ(powers O F d,U)) :
    powerFrame O G d hi ((powerInFrames O F G a d).app U x) =
      res hi (value O F G a i) ^ d * powerFrame O F d hi x := by
  change res (le_inf le_rfl hi) (factor O (value O F G a) d U i * x.val i) =
    res hi (value O F G a i) ^ d * res (le_inf le_rfl hi) (x.val i)
  rw [map_mul, factor, map_pow, ← RingHom.comp_apply, ← openCoefficientRestriction_trans]

theorem powerFrame_global (x : actualZariskiLinePowerSections O (change O F) d) :
    powerFrame O F d hi (openModuleRestriction (powers O F d) le_top x) =
      coord O F hi (DirectSum.of (actualZariskiLinePowerSections O (change O F)) d x) := by
  rw [coord_of]
  change res (le_inf le_rfl hi) (res (inf_le_inf_right (O i) le_top) (x.val i)) = _
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans]

theorem powerInFrames_global (x : actualZariskiLinePowerSections O (change O F) d) :
    mapInFrames O F G a (DirectSum.of (actualZariskiLinePowerSections O (change O F)) d x) =
      DirectSum.of (actualZariskiLinePowerSections O (change O G)) d
        ((powerInFrames O F G a d).app ⊤ x) :=
  ringMap_of _ _ _ _ (value_compatible O F G a) d x

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
