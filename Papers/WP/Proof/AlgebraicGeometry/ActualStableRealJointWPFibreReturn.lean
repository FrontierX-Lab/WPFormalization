import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreJet

/-! Compute the returned cotangent weight on the unchanged curve. -/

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


variable (U : UniformizesCurves hr) (a : F ⟶ G) (r : unit K₀ ≅ markedCotangent G 0)
    (A : AtMark F) (x : Retained.Chart F 0)

def returnedFrame := r ≪≫ (stableMarkedCotangent_iso a 0).symm

theorem returned_weight :
    cotangentWeight hr U r = A.weight hr x (returnedFrame a r) U := by
  have he : AtMark.frameFactor (asIso a) (returnedFrame a r) r = 1 := by
    rw [AtMark.frameFactor, asIso_hom, returnedFrame, ← Iso.trans_assoc,
      Iso.trans_assoc r, Iso.symm_self_id, Iso.trans_refl, Iso.self_symm_id]
    exact map_one (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
  have hs := cotangentWeight_change hr U U (asIso a) (returnedFrame a r) r
  rw [he, Complex.normSq_one, one_mul, any_weight hr U U (returnedFrame a r) A x] at hs
  exact hs.symm

open Vertical Deligne.Adjunction
variable {C : StableMarkedCurveFamily K₀ g n} [Smooth C.prestable.projection]
    (B : Lift hr C) [IsIso B.contract] (hB : ∀ j, B.point ≠ C.prestable.marks j)

local notation "H" => Fresh.ofPoint C (Lift.point B) (Lift.section_eq B) hB
local notation "Z" => Fresh.family (H)

def backArrow : B.source ⟶ Z :=
  { iso := asIso B.contract
    hom_over := B.over_base
    marks := Fin.cases (show B.source.prestable.marks 0 ≫ B.contract = B.point from rfl)
      (fun i => B.marks i) }

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
