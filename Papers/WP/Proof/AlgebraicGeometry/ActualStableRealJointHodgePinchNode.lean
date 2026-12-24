import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchSheaf

/-! Both original marked cotangents are the two branches of the actual pinched field curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.UniversalSmoothing.GRR

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
local notation "k" => Spec (CommRingCat.of K)
local notation:max "pt " A:max => Spec (CommRingCat.of A)

variable {g n : ℕ} (C : StableMarkedCurveFamily (pt K) g (n + 2))
variable (P : Pinch C.prestable.projection (C.prestable.marks 0) (C.prestable.marks 1))

theorem Pinch.base_section : P.base ≫ P.d = 𝟙 _ := by
  rw [Pinch.base,← P.identify_first,Category.assoc,P.over_base,C.prestable.section_eq 0]

set_option maxHeartbeats 1300000 in
-- All three conormals are computed on the chosen open neighbourhoods of the pinching.
def Pinch.originCotangent :
    conormal P.base ≅ markedCotangent C 0 ⊞ markedCotangent C 1 := by
  let _ := isClosedImmersion_of_comp_eq_id P.d P.base (Pinch.base_section C P)
  let _ := stableMarked_section_isClosedImmersion C 0
  let _ := stableMarked_section_isClosedImmersion C 1
  let r := openMark (actualPinchOriginResidue P.f P.l) P.j P.base rfl
  let a := openMark P.f P.u (C.prestable.marks 0) P.a_eq
  let b := openMark P.l P.u (C.prestable.marks 1) P.b_eq
  exact r ≪≫ splitSheaf P.f P.l P.ne ≪≫ biprod.mapIso a.symm b.symm

def nodeCotangent [IsAlgClosed K] :
    conormal (pinch C).base ≅ markedCotangent C 0 ⊞ markedCotangent C 1 :=
  Pinch.originCotangent C (pinch C)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
