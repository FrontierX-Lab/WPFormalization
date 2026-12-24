import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchComponents

/-! The components of the node isomorphism are the actual normalization pullbacks. -/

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

set_option maxHeartbeats 1100000 in
-- Use the open immersion at the normalization point and the actual pinching square.
theorem Pinch.origin_fst :
    (Pinch.originCotangent C P).hom ≫ biprod.fst =
      along P.base (C.prestable.marks 0) P.m P.identify_first := by
  let _ := isClosedImmersion_of_comp_eq_id P.d P.base (Pinch.base_section C P)
  let _ := stableMarked_section_isClosedImmersion C 0
  let _ := stableMarked_section_isClosedImmersion C 1
  let r := openMark (actualPinchOriginResidue P.f P.l) P.j P.base rfl
  let a := openMark P.f P.u (C.prestable.marks 0) P.a_eq
  let b := openMark P.l P.u (C.prestable.marks 1) P.b_eq
  apply pair_proj_fst r (splitSheaf P.f P.l P.ne) a b
  rw [splitSheaf_fst]
  exact (affine_square (actualPinchOriginResidue P.f P.l) P.f (P.f.equalizer P.l).val
    P.base (C.prestable.marks 0) P.m P.identify_first P.j P.u rfl P.a_eq
    P.local_map.w (point_f P.f P.l) (aug_left P.f P.l))

set_option maxHeartbeats 1100000 in
-- Use the open immersion at the normalization point and the actual pinching square.
theorem Pinch.origin_snd :
    (Pinch.originCotangent C P).hom ≫ biprod.snd =
      along P.base (C.prestable.marks 1) P.m P.identify_second := by
  let _ := isClosedImmersion_of_comp_eq_id P.d P.base (Pinch.base_section C P)
  let _ := stableMarked_section_isClosedImmersion C 0
  let _ := stableMarked_section_isClosedImmersion C 1
  let r := openMark (actualPinchOriginResidue P.f P.l) P.j P.base rfl
  let a := openMark P.f P.u (C.prestable.marks 0) P.a_eq
  let b := openMark P.l P.u (C.prestable.marks 1) P.b_eq
  apply pair_proj_snd r (splitSheaf P.f P.l P.ne) a b
  rw [splitSheaf_snd]
  exact (affine_square (actualPinchOriginResidue P.f P.l) P.l (P.f.equalizer P.l).val
    P.base (C.prestable.marks 1) P.m P.identify_second P.j P.u rfl P.b_eq
    P.local_map.w (point_l P.f P.l) (aug_right P.f P.l))

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
