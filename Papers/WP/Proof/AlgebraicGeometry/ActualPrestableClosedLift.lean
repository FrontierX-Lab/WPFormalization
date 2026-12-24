import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableClosedVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLinePowerResidueLift

/-! Lifting high powers of the logarithmic line from a stable closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog

open WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

open ValuedPower PositiveTest
variable {R : Type} [CommRing R] [IsLocalRing R] {g n : ℕ}
    (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
    (A : LogarithmicFiniteFrames F)

local notation "O" => opens F A
local notation "Q" => F.projection
local notation "u" => frameCoeff (O) A.frame
local notation "k" => IsLocalRing.ResidueField R
local notation "r" => Spec.algebraMap R (k)
local notation "v" => pullback.fst (Q) (r)

theorem closed_lift [Algebra ℚ R] (hc : ClosedStable F) (hr : 2 < 2 * g + n)
    {ρ : Polynomial ℚ →+* R} (f : F.curve ⟶ Line ℚ R ρ) [IsFinite f]
    (hf : f ≫ toBase ℚ R ρ = (Q)) :
    ∃ m : ℕ, ∀ d : ℕ, m ≤ d → Function.Surjective
      (actualZariskiLinePowerSections_pullback (O) (u) (v) d) := by
  let _ : Flat (f ≫ toBase ℚ R ρ) := by rw [hf]; exact F.flat
  have H : IsPullback (v) (pullback.snd (Q) (r)) (f ≫ toBase ℚ R ρ) (r) := by
    rw [hf]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨m, hm⟩ := closed_vanishing F A hc hr
  let _ := structureHasExt (pullback (Q) (r))
  exact ⟨m, fun d hd =>
    actualFiniteRelativeProjectiveLine_powerSections_liftResidue f (O) A.frame H d A.covers
      (hm d hd)⟩

theorem closed_positive [Algebra ℂ R] (hc : ClosedStable F) (hr : 2 < 2 * g + n) :
    ActualPositivePowerCover (O) (u) (v) := by
  let _ : Algebra ℂ (k) := ((algebraMap R (k)).comp (algebraMap ℂ R)).toAlgebra
  exact (stable_iff_cover F A (r) hr).mp hc

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
