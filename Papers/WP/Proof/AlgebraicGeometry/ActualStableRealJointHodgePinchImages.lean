import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchTransverse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchTransport

/-! Conormal blocks of the comparison of two points of the original stable atlas. -/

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

open ComplexEtale StableReal
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ} (r : 2 < 2 * (g + 1) + n)
local notation "Curve" => StableMarkedCurveFamily (S₀) g (n + 2)

structure NodeImage (C : StableMarkedCurveFamily (S₀) g (n + 2)) where
  index : Charts r
  base : (S₀) ⟶ (families r index).base
  ground_eq : base ≫ (families r index).ground = 𝟙 _
  arrow : join C ⟶ cartesianStableFamily (families r index).family base

theorem image_exists (C : StableMarkedCurveFamily (S₀) g (n + 2)) : Nonempty (NodeImage r C) := by
  obtain ⟨i,s,hs,⟨w⟩⟩ := lift_to_fibre r C (pinch C)
  exact ⟨⟨i,s,hs,w⟩⟩

def atlasImage (C : StableMarkedCurveFamily (S₀) g (n + 2)) : NodeImage r C :=
  (image_exists r C).some

namespace NodeImage
variable {r} {C D : StableMarkedCurveFamily (S₀) g (n + 2)}
    (X : NodeImage r C) (Y : NodeImage r D)

abbrev fibre := cartesianStableFamily (families r X.index).family X.base

def sectionAt : (S₀) ⟶ X.fibre.prestable.curve := (pinch C).base ≫ X.arrow.iso.hom

theorem singular : ¬ SmoothAt X.fibre.prestable.projection (X.sectionAt o) :=
  image_singular r C (pinch C) X.index X.base X.arrow

def split : conormal X.sectionAt ≅ markedCotangent C 0 ⊞ markedCotangent C 1 :=
  Pinch.chartCotangent (pinch C) X.arrow.iso

variable (a : Pinch.Oriented (pinch C) (pinch D))

def compare : X.fibre ⟶ Y.fibre := X.arrow.symm ≫ a.val ≫ Y.arrow

theorem compare_point :
    Y.sectionAt ≫ (compare X Y a).iso.inv = X.sectionAt :=
  Pinch.changeNode_point _ _ X.arrow.iso Y.arrow.iso a

def compareBlocks :
    markedCotangent C 0 ⊞ markedCotangent C 1 ⟶ markedCotangent D 0 ⊞ markedCotangent D 1 :=
  X.split.inv ≫ along X.sectionAt Y.sectionAt (compare X Y a).iso.inv
    (compare_point X Y a) ≫ Y.split.hom

theorem compare_blocks :
    compareBlocks X Y a = Pinch.blocks (pinch C) (pinch D) a :=
  Pinch.chart_blocks _ _ X.arrow.iso Y.arrow.iso a

end NodeImage

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
