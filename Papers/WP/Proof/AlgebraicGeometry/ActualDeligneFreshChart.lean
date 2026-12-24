import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshSectionInclusion

/-! A Cartier neighbourhood of the added mark in the two actual logarithmic atlases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open AlgebraicGeometry.Scheme.IdealSheafData
open TopologicalSpace

open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

open ArbitraryLogarithmic Coefficients

local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

abbrev coverOf {m : ℕ} (H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g m)
    (i : Fin (C H).size) := ((C H).opens i).val

local notation "O" => coverOf (old F h)
local notation "P" => coverOf F
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C (old F h))
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)
local notation "ι" => inclusionLine F h

structure Chart where
  i : Fin (C (old F h)).size
  j : Fin (C F).size
  U : F.prestable.curve.affineOpens
  hi : U.val ≤ O i
  hj : U.val ≤ P j
  contains : last F ⁻¹ᵁ U.val = ⊤
  t : Γ(F.prestable.curve, U.val)
  equation : (last F).ker.ideal U = Ideal.span {t}
  regular : IsLeftRegular t
  factor : ∃ w : Γ(F.prestable.curve, U.val), IsUnit w ∧
    openCoefficientRestriction (le_inf hi hj)
      (value (joint O P) (jointLeft O A P) (jointRight O P B) ι (i,j)) = w * t

set_option maxHeartbeats 1450000 in
-- The closed point fixes a common affine chart valid along the entire section.
theorem chart_exists [IsLocalRing R] : Nonempty (Chart F h) := by
  let x := last F (IsLocalRing.closedPoint R)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup O by rw [(C (old F h)).covers]; trivial)
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (show x ∈ iSup P by rw [(C F).covers]; trivial)
  obtain ⟨U, hx, hk, t, ht, hr, ha⟩ := local_equation F h x
    (show x ∈ O i ⊓ P j from ⟨hi,hj⟩)
  refine ⟨⟨i, j, U, hk.trans inf_le_left, hk.trans inf_le_right,
    (IsLocalRing.closedPoint_mem_iff (last F ⁻¹ᵁ U.val)).mp hx, t, ht,
    (isRightRegular_iff_mem_nonZeroDivisorsRight.mpr hr).left_of_commute
      (fun _ => Commute.all _ _), ?_⟩⟩
  let W := joint O P
  let D := jointLeft O A P
  let E := jointRight O P B
  let k : U.val ≤ W (i,j) := hk
  let m : Γ(L (old F h),U.val) ≃ₗ[Γ(F.prestable.curve,U.val)] Γ(F.prestable.curve,U.val) :=
    actualOpenFrameSections (D (i,j)) k
  let l := actualOpenFrameSections (E (i,j)) k
  obtain ⟨w, hw, hw'⟩ := ha m l
  refine ⟨w, hw, ?_⟩
  have hc := read (X := F.prestable.curve) W D E ι k (m.symm 1)
  change l ((inclusionLine F h).app U.val (m.symm 1)) =
    openCoefficientRestriction k (value W D E ι (i,j)) * m (m.symm 1) at hc
  rw [hw', LinearEquiv.apply_symm_apply, mul_one, mul_one] at hc
  exact hc.symm

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
