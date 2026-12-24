import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchImages
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchMetric

/-! The diagonal coefficients are the actual atlas cotangent transitions. -/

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

namespace NodeImage
variable {r} {C D : StableMarkedCurveFamily (S₀) g (n + 2)}
    (X : NodeImage r C) (Y : NodeImage r D)
    (a : Pinch.Oriented (pinch C) (pinch D))

def readBlock {K : Type} [Field K]
    {A B : StableMarkedCurveFamily (pt K) g (n + 2)}
    (b : markedCotangent A 0 ⊞ markedCotangent A 1 ⟶
      markedCotangent B 0 ⊞ markedCotangent B 1) (s : Bool) :
    markedCotangent A (Pinch.slot n s) ⟶ markedCotangent B (Pinch.slot n s) :=
  match s with
  | false => biprod.inl ≫ b ≫ biprod.fst
  | true => biprod.inr ≫ b ≫ biprod.snd

def diagonal (s : Bool) :
    markedCotangent C (Pinch.slot n s) ⟶ markedCotangent D (Pinch.slot n s) :=
  readBlock (A := C) (B := D) (compareBlocks X Y a) s

theorem diagonal_eq (s : Bool) :
    diagonal X Y a s = Pinch.diagonal (pinch C) (pinch D) a s := by
  rw [diagonal,compare_blocks]
  cases s <;> rfl

def lineIso (s : Bool) :
    markedCotangent C (Pinch.slot n s) ≅ markedCotangent D (Pinch.slot n s) := by
  have h : IsIso (diagonal X Y a s) := by
    rw [diagonal_eq]
    exact (Pinch.branchIso (pinch C) (pinch D) a s).isIso_hom
  exact asIso (diagonal X Y a s)

theorem line_iso (s : Bool) : lineIso X Y a s = Pinch.branchIso (pinch C) (pinch D) a s :=
  Iso.ext (diagonal_eq X Y a s)

end NodeImage

open ComplexEtale.Pieces WP.Geometry.IntrinsicConormalMatching.Coherence
variable {d : ℕ} {ι : Type} {Y : ι → Family g (n + 2)} {P : Pieces Y d}
    {i j : Index Y} {x y : Model d}
    (X : NodeImage r (P.curve i x)) (Z : NodeImage r (P.curve j y))
    (a : Pinch.Oriented (glued P i x) (glued P j y))

def imageScalar (s : Bool) : ℂ :=
  complexPointEval (𝟙 (S₀))
    (unitIsoCoefficient ((Separating.frame P i x (Pinch.slot n s) ≪≫
      NodeImage.lineIso X Z a s) ≪≫
      (Separating.frame P j y (Pinch.slot n s)).symm)).val

theorem image_scalar (s : Bool) :
    imageScalar r X Z a s = nodeScalar (P := P) a s := by
  rw [imageScalar,NodeImage.line_iso]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
