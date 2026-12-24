import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSheetBound

/-! A large marked disk realizes a short positive word in its two peripheral generators. -/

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


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric

open IsManifold Developing
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicBoundary
open scoped Real
local notation "πi" => (Complex.ofReal Real.pi * Complex.I)
local notation "tw" => (2 * Complex.ofReal Real.pi * Complex.I)
local notation "SL₂" => SL(2, ℝ)

open Sphere
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "D₀" => Deck (Subtype.val R₀)
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
variable (ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
local notation "Γ" => linearGroup (BorderedWP.markedImage ρ)
local notation "π₀" => OrbitSurface.projection Γ
local notation "op" => oldPoint (Γ) ∘ π₀
local notation "X" => CompleteSurface (BorderedWP.markedImage ρ)


local notation "i₀" => (Complex.ofReal (Real.pi / 2) * Complex.I)
local notation "m" => BorderedWP.markedImage ρ
local notation "G" z:max i:max => z * PeripheralSystem.generator P i * z⁻¹

theorem disk_short {S : ℝ} (hs : 0 < S) (i j : Fin n) (Φ : ℂ → X)
    (hi : Φ 1 = markedCentre ρ i) (hj : Φ (-1) = markedCentre ρ j)
    (hf : ∀ z : ℂ, ‖z‖ < Real.exp (S * Real.pi) → Conformal (m) Φ z ∧
      (z ≠ 1 → z ≠ -1 → Filling.Ordinary (m) (Φ z))) :
    ∃ a b : D₀, physicalLength (ρ.val.hom ((G b j) * (G a i))) ≤ 2 * Real.pi / S := by
  let B := Φ ∘ Complex.cosh
  let R := S * Real.pi
  have hr : 0 < R := mul_pos hs Real.pi_pos
  have he := Real.one_lt_exp_iff.mpr hr
  have hp := (hf 1 (by rw [norm_one];exact he)).1
  have hn := (hf (-1) (by rw [norm_neg,norm_one];exact he)).1
  have hb (z) (hz : z ∈ halfSheet R) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ B z := by
    have hc : ContDiffAt ℂ ∞ Complex.cosh z := by fun_prop
    exact ((hf _ (strip_bound hz)).1.1.of_le (by simp)).comp z hc.contMDiffAt
  have ho (z) (hz : z ∈ halfSheet R) : B z ∈ range (oldPoint (Γ)) :=
    (hf _ (strip_bound hz)).2 hz.2.2.1 hz.2.2.2
  obtain ⟨H,hH,hH',hh⟩ := sheet_lift (Γ) hr B hb ho
  obtain ⟨a,b,hw⟩ := sheet_product h ρ hr i j hp hn hi hj H hH hH'
  exact ⟨a,b,strip_length hs hh hw⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
