import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNLifts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPositiveSlices

/-! Chart approximation from convergence of two-forms with actual twist contractions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)


variable {m : ℕ} (W : (domains hr).FiniteCover m)
  {π : Fin m → RealModel (WP.dimension g n) → BorderedWP.Moduli P L}
  {δ : Fin m → RealModel (WP.dimension g n) → ℝ}

local instance measurableAlt (d : ℕ) : MeasurableSpace (Alt d 2) := borel _

local instance borelAlt (d : ℕ) : BorelSpace (Alt d 2) := ⟨rfl⟩

/-- The required two-form convergence is only on the support of each active weight. -/
def SmoothLimit (α : Fin m → V → Alt (WP.dimension g n) 2) (L : Fin n → ℝ) : Prop :=
  (∀ i, Measurable (α i)) ∧ ∃ η : ℕ → Primitive hr,
    (∀ i, ∀ᵐ z : V, (W.piece i).realWeight z ≠ 0 →
      Tendsto (fun j => (regular hr L (η j)).val.val (W.piece i).target z)
        atTop (𝓝 (α i z))) ∧
    (∀ i, ∃ b : V → ℝ, Integrable b ∧ ∀ j, ∀ᵐ z : V,
      ‖weightedDensity hr W (regular hr L (η j)) i z‖ ≤ b z)

def Compares (π : Fin m → V → BorderedWP.Moduli P L)
    (α : Fin m → V → Alt (WP.dimension g n) 2) : Prop :=
  ∀ a, ∃ U : Lifts hr W (region F O a) (quotient F) π
    (BorderedWP.actualStabilizer P L C (O.centre a)), U.Compatible hr W α

variable {α : Fin m → RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2}

theorem chart_symplectic (hπ : ∀ i, Measurable (π i))
    (h : Compares hr F O W π α) (hl : SmoothLimit hr W α L) :
    ChartApproximation hr ν L := by
  obtain ⟨hα,η,hl,hb⟩ := hl
  have hR : Registered hr F O W π (derivativeDensity α) := by
    intro a
    obtain ⟨U,hu⟩ := h a
    exact ⟨U.registration hr W hu⟩
  apply chart hr F O W hπ (fun i =>
    (liouville_continuous (WP.dimension g n)).measurable.comp (hα i)) hR η _ hb
  intro i
  filter_upwards [hl i] with z hz
  intro h'
  simp_rw [fun Ω => chart_density hr W Ω i z h']
  exact ((liouville_continuous _).continuousAt.tendsto).comp (hz h')

open WP.V5.Local.WPSource

def SymplecticComparison (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) : Prop :=
  let P := actualWPPeripheral g n hr
  let F := actualWPStableFN g n hr L hL
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  ∃ (O : BorderedWP.OrbifoldMeasureCharts P F M C (actualWPStableMeasure g n hr L hL))
    (m : ℕ) (W : (domains hr).FiniteCover m)
    (π : Fin m → V → BorderedWP.Moduli P L) (α : Fin m → V → Alt (WP.dimension g n) 2),
    (∀ i, Measurable (π i)) ∧ Compares hr F O W π α ∧ SmoothLimit hr W α L

theorem positive_symplectic
    (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n) (hL : ∀ i, 0 ≤ L i),
      0 < WP.dimension g n → SymplecticComparison hs L hL) : PositiveApproximation := by
  intro g n L hs hL hd
  obtain ⟨O,m,W,π,α,hπ,hc,hl⟩ := h g n L hs hL hd
  exact chart_symplectic hs (actualWPStableFN g n hs L hL) O W hπ hc hl

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
