import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreReturn

/-! Identify the test derivative with the actual coefficient on the affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F G : StableMarkedCurveFamily K₀ g (n + 1)}
    [Smooth F.prestable.projection] [Smooth G.prestable.projection]

namespace Surface


open Vertical Deligne.Adjunction
variable {C : StableMarkedCurveFamily K₀ g n} [Smooth C.prestable.projection]
    (B : Lift hr C) [IsIso B.contract] (hB : ∀ j, B.point ≠ C.prestable.marks j)

local notation "H" => Fresh.ofPoint C (Lift.point B) (Lift.section_eq B) hB
local notation "Z" => Fresh.family (H)


variable (s : unit B.A.base ≅ markedCotangent B.A.family 0)
    (q : C.prestable.curve)
local notation "M" => Deligne.Adjunction.atlas C
local notation "W" => ActualRelativeCanonicalModuleFrame.originalOpen (M q)
local notation "r" => fibreFrame (Lift.x B) s
local notation "e" => MarkedFamilyIso.symm (backArrow hr B hB)
local notation "b" => returnedFrame (e) (r)

omit [Smooth C.prestable.projection] in
def jetFunction (t : Γ(C.prestable.curve, W)) : Γ(C.prestable.curve, W) := by
  let _ := Deligne.Adjunction.separated C
  exact actualCanonicalModuleAtlasLine_sectionFrame M (le_refl (W))
    (actualValuationAtlasDerivative M (M q).originalOpen_isAffine le_rfl t)


theorem read_at_fresh (A : AtMark (Z)) (x : Retained.Chart (Z) 0)
    (h : ⊤ ≤ B.point ⁻¹ᵁ W) (l : x.U.val ≤ W) (t : Γ(C.prestable.curve, W)) :
    deriv (A.D.readOn t) 0 =
      actualMarkedOpenEvaluation B.point (W) h (jetFunction (C := C) q t) *
        number B s q h * A.frameValue x (b) := by
  let _ := separated C
  let _ : Scheme.IsSeparated (Z).prestable.curve := Deligne.Adjunction.separated C
  have hj := open_jet A x (b) (M) q (pointAdjunction C B.point B.section_eq)
    (point_along C B.point B.section_eq) h l t
  rw [number_formula B.point B.section_eq B s q h rfl h, intrinsic]
  simp only [Category.assoc]
  exact hj

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
