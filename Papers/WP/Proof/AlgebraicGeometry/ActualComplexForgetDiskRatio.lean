import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskMeromorphic

/-! Triple frame compatibility of the actual regular coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

namespace Disk

variable {X : Scheme.{0}} {p : X ⟶ k} (D : Disk p) {x : ℂ} {U V : X.Opens}


open WP.AlgebraicGeometry.CurveGenus SignedDegree

open WP.Geometry WP.Geometry.ModuleHomSheaf Moving.Radial
variable [X.IsSeparated] (A : ∀ y : X, ActualRelativeCanonicalModuleFrame p y)
    (i j : X)



theorem ratio_mul (l : X)
    (hi : ⊤ ≤ D.point x ⁻¹ᵁ (A i).originalOpen)
    (hj : ⊤ ≤ D.point x ⁻¹ᵁ (A j).originalOpen)
    (hl : ⊤ ≤ D.point x ⁻¹ᵁ (A l).originalOpen) :
    D.ratio A i j x * D.ratio A j l x = D.ratio A i l x := by
  let W := (A i).originalOpen ⊓ (A j).originalOpen ⊓ (A l).originalOpen
  have hw : ⊤ ≤ D.point x ⁻¹ᵁ W := le_inf (le_inf hi hj) hl
  have a : W ≤ (A i).originalOpen := inf_le_left.trans inf_le_left
  have b : W ≤ (A j).originalOpen := inf_le_left.trans inf_le_right
  have c : W ≤ (A l).originalOpen := inf_le_right
  rw [D.read_ratio A i j a b hw,D.read_ratio A j l b c hw,
    D.read_ratio A i l a c hw,← map_mul]
  apply congrArg
  rw [coefficient_mul]
  change actualCanonicalModuleAtlasLine_sectionFrame A a
    ((actualCanonicalModuleAtlasLine_sectionFrame A b).symm
      (actualCanonicalModuleAtlasLine_sectionFrame A b
        ((actualCanonicalModuleAtlasLine_sectionFrame A c).symm 1))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem same_ratio (E : Disk p) {y : ℂ} (he : D.point x = E.point y) :
    D.ratio A i j x = E.ratio A i j y := by
  classical
  let W := (A i).originalOpen ⊓ (A j).originalOpen
  exact congrArg (fun t : Point X => if h : ⊤ ≤ t ⁻¹ᵁ W then
    actualMarkedOpenEvaluation t W h (coefficient A inf_le_left inf_le_right) else 0) he

end Disk

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
