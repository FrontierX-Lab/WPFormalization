import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchImageScalar

/-! Hermitian metric computed on the genus-raised atlas with any choice of fibre presentations. -/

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

open ComplexEtale StableReal ComplexEtale.Pieces
open WP.Geometry.Cohomology
open scoped ContDiff
variable {g n d : ℕ} (r : 2 < 2 * (g + 1) + n)
    {ι : Type} {Y : ι → Family g (n + 2)} {P : Pieces Y d}
    (X : ∀ i x, NodeImage r (P.curve i x))
    (u : Cutoff P) {i : Index Y} {x : Model d}

def imageTrace (i : Index Y) (x : Model d) (s : Bool) : ℝ :=
  ∑ᶠ z : Sheets u i x, u.weight z.1.val *
    Complex.normSq (imageScalar r (P := P) (i := i) (x := x) (j := u.target) (y := z.1.val)
      (X i x) (X u.target z.1.val) z.2 s)

theorem image_trace (i : Index Y) (x : Model d) (s : Bool) :
    imageTrace r X u i x s = nodeTrace u i x s := by
  unfold imageTrace nodeTrace
  apply finsum_congr
  intro z
  rw [image_scalar]

variable {J : Type} (U : Cutoffs P J) (R : P.Pairs) (s : Bool)

def imageNorm (i : Index Y) (x : Model d) : ℝ :=
  ∑ᶠ j, imageTrace r X (U.piece j) i x s

theorem image_norm : imageNorm r X U s = nodeNorm U s := by
  funext i x
  unfold imageNorm nodeNorm
  exact finsum_congr fun j => image_trace r X (U.piece j) i x s

variable [∀ i, LocallyOfFiniteType (Y i).ground]

def imageMetric : Hermitian.Metric (line R (Pinch.slot n s)) where
  normSq := imageNorm r X U s
  positive := by rw [image_norm]; exact (nodeMetric U R s).positive
  smooth := by rw [image_norm]; exact (nodeMetric U R s).smooth
  compatible := by rw [image_norm]; exact (nodeMetric U R s).compatible

theorem image_connection :
    chern R (Pinch.slot n s) (imageMetric r X U R s) = nodeConnection U R s := by
  have h : ∀ m m' : Hermitian.Metric (line R (Pinch.slot n s)), m.normSq = m'.normSq → m = m' := by
    intro m m' he
    cases m
    cases m'
    dsimp only at he
    cases he
    rfl
  rw [h (imageMetric r X U R s) (nodeMetric U R s) (image_norm r X U s)]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
