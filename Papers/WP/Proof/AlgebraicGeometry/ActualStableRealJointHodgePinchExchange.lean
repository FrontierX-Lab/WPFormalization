import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopExchange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchNode

/-! The node stabilizer fixes or exchanges its normalization sections. -/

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
local notation "p" => C.prestable.projection
local notation "a" => C.prestable.marks 0
local notation "b" => C.prestable.marks 1

theorem source_over : (ν) ≫ (p) = (p) := by
  have h : u.val.iso.hom ≫ P.d = P.d := u.val.hom_over
  rw [← P.over_base,← Category.assoc,source_eq,Category.assoc,h]

theorem source_marks :
    ((a) ≫ (ν) = (a) ∧ (b) ≫ (ν) = (b)) ∨
    ((a) ≫ (ν) = (b) ∧ (b) ≫ (ν) = (a)) := by
  let _ := C.prestable.proper
  have h (i : Fin (n + 2)) : (C.prestable.marks i ≫ (ν)) ≫ (p) = 𝟙 _ := by
    rw [Category.assoc,source_over,C.prestable.section_eq]
  rcases dichotomy P u with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨section_ext (h 0) (C.prestable.section_eq 0) h₁,
      section_ext (h 1) (C.prestable.section_eq 1) h₂⟩
  exact Or.inr ⟨section_ext (h 0) (C.prestable.section_eq 1) h₁,
    section_ext (h 1) (C.prestable.section_eq 0) h₂⟩

theorem fixed_base : P.base ≫ u.val.iso.hom = P.base := by
  have h : (a) ≫ P.m = P.base := P.identify_first
  rw [← h,Category.assoc,← source_eq,← Category.assoc]
  rcases source_marks P u with h'|h'
  · rw [h'.1]
  rw [h'.1]
  exact P.identify_second.trans h.symm

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
