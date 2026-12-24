import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneZeroPullback

/-! The scheme of zeros defined by a homogeneous element of the actual
stable logarithmic section ring, over any commutative base ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {X Y Z : Scheme.{0}} {ι : Type}

namespace Vanishing

variable {R T : Type} [CommRing R] [CommRing T] {g n d : ℕ}
    (F : StableMarkedCurveFamily (pt R) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X₀" => F.prestable.curve
abbrev charts (i : Fin (A).size) : (X₀).Opens := ((A).opens i).val
abbrev coeff := frameUnit (charts F) (A).frame
abbrev Power (d : ℕ) := actualZariskiLinePowerSections (charts F) (coeff F) d

theorem affine (i : Fin (A).size) : IsAffineOpen (W (charts F) i) := by
  rw [W, top_inf_eq]
  exact ((A).opens i).property

theorem immersion (i : Fin (A).size) : IsAffineHom (W (charts F) i).ι := by
  let _ : IsAffine (W (charts F) i).toScheme := affine F i
  let _ : IsProper q := F.prestable.proper
  let _ : IsAffineHom ((W (charts F) i).ι ≫ q) := isAffineHom_of_isAffine _
  exact IsAffineHom.of_comp _ q

attribute [local instance] immersion

def readSection (v : actualStablePowerPiece F d) : Power F d :=
  (show ∃ t : Power F d, DirectSum.of (Power F) d t = v.val from v.property).choose

theorem section_eq (v : actualStablePowerPiece F d) :
    DirectSum.of (Power F) d (readSection F v) = v.val :=
  (show ∃ t : Power F d, DirectSum.of (Power F) d t = v.val from v.property).choose_spec

theorem section_of {v : actualStablePowerPiece F d} {t : Power F d}
    (h : DirectSum.of (Power F) d t = v.val) : readSection F v = t :=
  DirectSum.of_injective d ((section_eq F v).trans h.symm)

def ideal (v : actualStablePowerPiece F d) : (X₀).IdealSheafData :=
  zeroIdeal (charts F) (coeff F) (readSection F v) (affine F)

theorem ideal_eq {v : actualStablePowerPiece F d} {t : Power F d}
    (h : DirectSum.of (Power F) d t = v.val)
    (f : Y ⟶ X₀) [QuasiCompact f] (he : Equation (charts F) (coeff F) f t) :
    ideal F v = f.ker := by
  rw [ideal, section_of F h]
  exact zero_eq_kernel _ _ _ _ (A).covers f he

def projection (v : actualStablePowerPiece F d) := (ideal F v).subschemeι ≫ q

instance proper (v : actualStablePowerPiece F d) : IsProper (projection F v) := by
  let _ : IsProper q := F.prestable.proper
  unfold projection
  infer_instance

end Vanishing

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
