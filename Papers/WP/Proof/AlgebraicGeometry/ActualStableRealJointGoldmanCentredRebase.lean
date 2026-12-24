import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCentredUnique

/-! Rebase the canonical mirror section on the original Fenchel–Nielsen chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

namespace Reflection

variable (e : MulAut (Deck G.val))
  (κ : BorderedWP.MarkedRepresentation P L → BorderedWP.MarkedRepresentation P L)
  (hκ : ∀ (r : BorderedWP.MarkedRepresentation P L) b,
    (κ r).val.hom b = reflectingPSL (r.val.hom (e b)))

local notation "B₀" => centredFN (intrinsicFN F) e κ hκ

theorem centred_rebase (q : X₀) :
    raw (sectionFN F (mid_section (intrinsicFN F) e κ hκ)) q = raw (B₀) q := by
  let B := intrinsicFN F
  let σ := midpoint B e κ hκ ∘ zeroSection B
  have he : waist D (σ (waistPoint F q)) = waist D q :=
    ((mid_section B e κ hκ).2 _).trans (waist_chart F q).symm
  have h := angular_gap F (probes_around F) he
  change raw B q - raw B (σ (waistPoint F q)) = raw F q - raw F (σ (waistPoint F q)) at h
  change raw F q - raw F (σ (waistPoint F q)) = raw B q - raw B (σ (waistPoint B q))
  rw [point_independent F B]
  exact h.symm

theorem centred_cuff (q : V → X₀) (y v w : V) :
    cuffPairing (sectionFN F (mid_section (intrinsicFN F) e κ hκ)) q y v w =
      cuffPairing (B₀) q y v w := by
  simp only [cuffPairing, angleVelocity, centred_rebase]

end Reflection

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
