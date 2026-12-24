import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedEquation
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshJetExactness

/-! Joint affine frames around the added section on a local base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.AlgebraicGeometry.CurveGenus

local notation:max "pt " R:max => Spec (CommRingCat.of R)


open WP.Geometry.GroundSections WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.ModuleHomSheaf.Gluing


open PrestableLog

open Scheme.IdealSheafData
open Opposite WP.Geometry.ModuleHomSheaf.LineFrame WP.Geometry.OriginalMarkedCartier
open WP.Geometry.SectionConormal.Comparison

variable {R : Type} [CommRing R] {g n : ℕ} (F : StableMarkedCurveFamily (pt R) g (n + 1))
    (k : Fin (n + 1))

local notation "Y" => Relative.retained F k
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase F

open ArbitraryLogarithmic Coefficients
local notation "O" => Relative.O F k (logarithmicFiniteFrames Y)
local notation "P" => Fresh.coverOf F
local notation "A" => LogarithmicFiniteFrames.frame (logarithmicFiniteFrames Y)
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame
  (actualStableLogarithmicFiniteFrames_arbitraryBase F)
local notation "ι" => inclusionLine F k

structure Chart where
  i : Fin (logarithmicFiniteFrames Y).size
  j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size
  U : F.prestable.curve.affineOpens
  hi : U.val ≤ O i
  hj : U.val ≤ P j
  contains : sectionAt F k ⁻¹ᵁ U.val = ⊤
  t : Γ(F.prestable.curve, U.val)
  equation : (sectionAt F k).ker.ideal U = Ideal.span {t}
  regular : IsLeftRegular t
  factor : ∃ w : Γ(F.prestable.curve, U.val), IsUnit w ∧
    openCoefficientRestriction (le_inf hi hj)
      (value (joint O P) (jointLeft O A P) (jointRight O P B) ι (i,j)) = w * t

set_option maxHeartbeats 1450000 in
-- The closed point fixes a common affine chart valid along the entire section.
theorem chart_exists [IsLocalRing R] : Nonempty (Chart F k) := by
  let x := sectionAt F k (IsLocalRing.closedPoint R)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup O by
    exact (logarithmicFiniteFrames Y).covers.symm ▸ Opens.mem_top x)
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (show x ∈ iSup P by
    rw [(actualStableLogarithmicFiniteFrames_arbitraryBase F).covers]; trivial)
  obtain ⟨U, hx, hk, t, ht, hr, ha⟩ := local_equation F k x
    (show x ∈ O i ⊓ P j from ⟨hi,hj⟩)
  refine ⟨⟨i, j, U, hk.trans inf_le_left, hk.trans inf_le_right,
    (IsLocalRing.closedPoint_mem_iff (sectionAt F k ⁻¹ᵁ U.val)).mp hx, t, ht,
    (isRightRegular_iff_mem_nonZeroDivisorsRight.mpr hr).left_of_commute
      (fun _ => Commute.all _ _), ?_⟩⟩
  let W := joint O P
  let D := jointLeft O A P
  let E := jointRight O P B
  let kk : U.val ≤ W (i,j) := hk
  let m : Γ(canonicalLogarithmicLine Y,U.val) ≃ₗ[Γ(F.prestable.curve,U.val)]
      Γ(F.prestable.curve,U.val) :=
    actualOpenFrameSections (D (i,j)) kk
  let l := actualOpenFrameSections (E (i,j)) kk
  obtain ⟨w, hw, hw'⟩ := ha m l
  refine ⟨w, hw, ?_⟩
  have hc := read (X := F.prestable.curve) W D E ι kk (m.symm 1)
  change l ((inclusionLine F k).app U.val (m.symm 1)) =
    openCoefficientRestriction kk (value W D E ι (i,j)) * m (m.symm 1) at hc
  rw [hw', LinearEquiv.apply_symm_apply, mul_one, mul_one] at hc
  exact hc.symm

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
