import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedChart

/-! The retained map is regular on every open of the joint cover. -/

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

open Coefficients

private abbrev X := F.prestable.curve

variable {ι : Type} (O : ι → (X F).Opens) (A : Frames
    (canonicalLogarithmicLine (Relative.retained F k)) O)
    (B : Frames (actualStableCanonicalLogarithmicLine_arbitraryBase F) O)

set_option maxHeartbeats 950000 in
-- Test cancellation on the affine Cartier charts inside the indicated frame.
theorem value_regular {i : ι} {U : (X F).Opens} (hu : U ≤ O i) :
    IsLeftRegular (openCoefficientRestriction hu (value O A B (inclusionLine F k) i)) := by
  let c := value O A B (inclusionLine F k) i
  intro a b he
  apply (X F).IsSheaf.section_ext
  intro x hx
  obtain ⟨V, hxV, hv, t, _, ht, hcoeff⟩ := local_equation F k x (show x ∈ U from hx)
  let kk := hv.trans hu
  let m : Γ(canonicalLogarithmicLine Y,V.val) ≃ₗ[Γ(X F,V.val)] Γ(X F,V.val) :=
    actualOpenFrameSections (A i) kk
  let l : Γ(L,V.val) ≃ₗ[Γ(X F,V.val)] Γ(X F,V.val) :=
    actualOpenFrameSections (B i) kk
  obtain ⟨w, hw, hw'⟩ := hcoeff m l
  have hc : openCoefficientRestriction kk c = w * t := by
    have hr := read (X := X F) O A B (inclusionLine F k) kk (m.symm 1)
    change l ((inclusionLine F k).app V.val (m.symm 1)) =
      openCoefficientRestriction kk c * m (m.symm 1) at hr
    rw [hw', LinearEquiv.apply_symm_apply, mul_one, mul_one] at hr
    exact hr.symm
  have hh := congrArg (openCoefficientRestriction hv) he
  change openCoefficientRestriction hv (openCoefficientRestriction hu c * a) =
    openCoefficientRestriction hv (openCoefficientRestriction hu c * b) at hh
  rw [map_mul, map_mul, ← RingHom.comp_apply, ← openCoefficientRestriction_trans, hc,
    mul_assoc, mul_assoc] at hh
  refine ⟨V.val, hv, hxV, ?_⟩
  have hreg := isRightRegular_iff_mem_nonZeroDivisorsRight.mpr ht
  exact hreg.left_of_commute (fun _ => Commute.all _ _) (hw.mul_right_inj.mp hh)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
