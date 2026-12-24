import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshCoefficientLocal

/-! The coefficient of the actual graded inclusion is regular on every subopen. -/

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

open Coefficients

private abbrev X := F.prestable.curve

variable {ι : Type} (O : ι → (X F).Opens) (A : Frames (L (old F h)) O)
    (B : Frames (L F) O)

set_option maxHeartbeats 950000 in
-- Test cancellation on the affine Cartier charts inside the indicated frame.
theorem value_regular {i : ι} {U : (X F).Opens} (hu : U ≤ O i) :
    IsLeftRegular (openCoefficientRestriction hu (value O A B (inclusionLine F h) i)) := by
  let c := value O A B (inclusionLine F h) i
  intro a b he
  apply (X F).IsSheaf.section_ext
  intro x hx
  obtain ⟨V, hxV, hv, t, _, ht, hcoeff⟩ := local_equation F h x (show x ∈ U from hx)
  let k := hv.trans hu
  let m : Γ(L (old F h),V.val) ≃ₗ[Γ(X F,V.val)] Γ(X F,V.val) :=
    actualOpenFrameSections (A i) k
  let l : Γ(L F,V.val) ≃ₗ[Γ(X F,V.val)] Γ(X F,V.val) :=
    actualOpenFrameSections (B i) k
  obtain ⟨w, hw, hw'⟩ := hcoeff m l
  have hc : openCoefficientRestriction k c = w * t := by
    have hr := read (X := X F) O A B (inclusionLine F h) k (m.symm 1)
    change l ((inclusionLine F h).app V.val (m.symm 1)) =
      openCoefficientRestriction k c * m (m.symm 1) at hr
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

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
