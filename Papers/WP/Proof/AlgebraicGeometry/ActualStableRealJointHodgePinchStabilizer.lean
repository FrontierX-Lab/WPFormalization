import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchCanonical
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchExchange

/-! Action of the node stabilizer on the normalized cotangent factors. -/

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

namespace Pinch
variable {g n : ℕ} {C : StableMarkedCurveFamily (pt K) g (n + 2)}
    [IsAlgClosed K] (P : Pair C) (u : Fix P)

local notation "ν" => Iso.hom (source P u)
local notation "a" => C.prestable.marks 0
local notation "b" => C.prestable.marks 1

def factorPull (i j : Fin (n + 2)) (h : C.prestable.marks j ≫ (ν) = C.prestable.marks i) :
    markedCotangent C i ⟶ markedCotangent C j :=
  along (C.prestable.marks i) (C.prestable.marks j) (ν) h

def fixedPull : conormal P.base ⟶ conormal P.base :=
  along P.base P.base u.val.iso.hom (fixed_base P u)

set_option maxHeartbeats 1100000 in
-- The normalization squares compare both marked sections with the pinched section.
theorem pull_dichotomy :
    (∃ (ha : (a) ≫ (ν) = (a)) (hb : (b) ≫ (ν) = (b)),
      fixedPull P u ≫ (originCotangent C P).hom =
        (originCotangent C P).hom ≫ biprod.map (factorPull P u 0 0 ha) (factorPull P u 1 1 hb)) ∨
    (∃ (ha : (a) ≫ (ν) = (b)) (hb : (b) ≫ (ν) = (a)),
      fixedPull P u ≫ (originCotangent C P).hom =
        (originCotangent C P).hom ≫ biprod.lift
          (biprod.snd ≫ factorPull P u 1 0 ha) (biprod.fst ≫ factorPull P u 0 1 hb)) := by
  have h := (source_eq P u).symm
  rcases source_marks P u with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · refine Or.inl ⟨ha,hb,?_⟩
    apply biprod.hom_ext
    · rw [Category.assoc,origin_fst,Category.assoc,biprod.map_fst,← Category.assoc,origin_fst]
      unfold factorPull fixedPull
      exact along_square P.base P.base (a) (a) u.val.iso.hom P.m P.m (ν)
        (fixed_base P u) P.identify_first P.identify_first ha h
    rw [Category.assoc,origin_snd,Category.assoc,biprod.map_snd,← Category.assoc,origin_snd]
    unfold factorPull fixedPull
    exact along_square P.base P.base (b) (b) u.val.iso.hom P.m P.m (ν)
      (fixed_base P u) P.identify_second P.identify_second hb h
  refine Or.inr ⟨ha,hb,?_⟩
  apply biprod.hom_ext
  · rw [Category.assoc,origin_fst,Category.assoc,biprod.lift_fst,← Category.assoc,origin_snd]
    unfold factorPull fixedPull
    exact along_square P.base P.base (b) (a) u.val.iso.hom P.m P.m (ν)
      (fixed_base P u) P.identify_second P.identify_first ha h
  rw [Category.assoc,origin_snd,Category.assoc,biprod.lift_snd,← Category.assoc,origin_fst]
  unfold factorPull fixedPull
  exact along_square P.base P.base (a) (b) u.val.iso.hom P.m P.m (ν)
    (fixed_base P u) P.identify_first P.identify_second hb h

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
