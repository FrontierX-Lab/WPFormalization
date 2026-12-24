import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedCoefficient

/-! A simultaneous Cartier chart giving the coefficient after omission. -/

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

open scoped nonZeroDivisors

private theorem flatAffineRestriction {X : Scheme.{0}} {U V : X.affineOpens} (h : V ≤ U) :
    (X.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op).hom.Flat := by
  have h' : V.val ≤ (𝟙 X) ⁻¹ᵁ U.val := h
  simpa [Scheme.Hom.appLE] using Scheme.Hom.flat_appLE (𝟙 X) U.property V.property h'

set_option maxHeartbeats 900000 in
-- Compare the original affine section ring actions after restriction.
private theorem restrictRegular {X : Scheme.{0}} {U V : X.affineOpens} (h : V ≤ U)
    (r : Γ(X, U.val)) (hr : r ∈ nonZeroDivisorsRight Γ(X, U.val)) :
    (X.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op).hom r ∈
      nonZeroDivisorsRight Γ(X, V.val) := by
  let R := Γ(X, U.val)
  let T := Γ(X, V.val)
  let f : R →+* T := (X.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op).hom
  let : Algebra R T := f.toAlgebra
  let : Module.Flat R T :=
    (RingHom.flat_algebraMap_iff (R := R) (S := T)).mp (flatAffineRestriction h)
  have hreg : r ∈ R⁰ := by
    have hright := isRightRegular_iff_mem_nonZeroDivisorsRight.mpr hr
    exact isRegular_iff_mem_nonZeroDivisors.mp
      ⟨hright.left_of_commute (fun _ => Commute.all _ _), hright⟩
  have hsmul := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := T) hreg
  intro x hx
  apply hsmul
  change f r * x = f r * 0
  rw [mul_comm (f r) x, hx, mul_zero]

private theorem smaller {X : Scheme.{0}} (I : X.IdealSheafData)
    {U V : X.affineOpens} (h : V ≤ U) {r : Γ(X,U.val)} (he : I.ideal U = Ideal.span {r})
    (hr : r ∈ nonZeroDivisorsRight Γ(X,U.val)) :
    ∃ t : Γ(X,V.val), I.ideal V = Ideal.span {t} ∧
      t ∈ nonZeroDivisorsRight Γ(X,V.val) := by
  refine ⟨_, ?_, restrictRegular h r hr⟩
  rw [← I.map_ideal h, he, Ideal.map_span, Set.image_singleton]
  rfl

private abbrev X := F.prestable.curve

set_option maxHeartbeats 1100000 in
-- Refine the two Cartier neighbourhoods simultaneously.
theorem local_equation {W : (X F).Opens} (x : X F) (hx : x ∈ W) :
    ∃ U : (X F).affineOpens, x ∈ U.val ∧ U.val ≤ W ∧
      ∃ (t : Γ(X F,U.val)), (sectionAt F k).ker.ideal U = Ideal.span {t} ∧
        t ∈ nonZeroDivisorsRight Γ(X F,U.val) ∧
        ∀ (c : Γ(canonicalLogarithmicLine Y,U.val) ≃ₗ[Γ(X F,U.val)] Γ(X F,U.val))
          (e : Γ(L,U.val) ≃ₗ[Γ(X F,U.val)] Γ(X F,U.val)),
          ∃ w : Γ(X F,U.val), IsUnit w ∧ ∀ a,
            e ((inclusionLine F k).app U.val a) = w * (t * c a) := by
  obtain ⟨A, r, hxA, ha, hra⟩ :=
    markingDivisorIdeal_effectiveCartier Y x
  obtain ⟨B, v, hxB, hb, hrb⟩ :=
    actualStableMarkedIdeal_effectiveCartier_over_any_base F k x
  obtain ⟨U, hu, hxu, hu'⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ W ⊓ A.val ⊓ B.val from ⟨⟨hx,hxA⟩,hxB⟩)
  let E : (X F).affineOpens := ⟨U, hu⟩
  have hA : E ≤ A := hu'.trans (inf_le_left.trans inf_le_right)
  have hB : E ≤ B := hu'.trans inf_le_right
  obtain ⟨s, hs, rs⟩ := smaller (oldDivisor F k) hA ha hra
  obtain ⟨t, ht, rt⟩ := smaller (sectionAt F k).ker hB hb hrb
  refine ⟨E, hxu, hu'.trans (inf_le_left.trans inf_le_left),
    t, ht, rt, ?_⟩
  intro c e
  exact coefficient F k E s t hs ht rs rt c e

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
