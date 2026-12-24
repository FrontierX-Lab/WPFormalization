import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledSlice

/-! A family of pointed biholomorphisms with smooth ordinary charts suffices. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable Pieces
open Collision (stable_succ dimension_succ)
open Physical.Liouville Pieces.Moving.FibreIntegral

namespace Surface

attribute [local instance] finiteType
variable {g n : ℕ} {hr : 2 < 2 * g + n}
variable {j : Index (families hr)} {x : Model (WP.dimension g n)}
    (S : System (Drop.forget hr) ((domains hr).curve j x))
    (hx : x ∈ (domains hr j).coordinates.domain)
    [Smooth ((domains hr).curve j x).prestable.projection]
    {a b : Fin S.size → Model (WP.dimension g n) × ℂ → ℂ}

local notation "χ₀" => System.familyCover S (comparisons hr) hx (dimension_succ hr)
  (atlas hr) (atlas (stable_succ hr))

open Physical.Holonomy.Goldman.Periods WP.V5.Spectral.FilledWeightCocycle
open scoped MatrixGroups

local notation "L₁" i => Patch.familyPoint (System.patch S i) (comparisons hr) hx
  (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))
local notation "μ₀" => System.motion S (comparisons hr) hx (dimension_succ hr)
  (atlas hr) (atlas (stable_succ hr))

local notation "B₀" => Model (WP.dimension g n)
local notation "X₀" => Point (PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable
  (StableMarkedFamilyOver.family (Pieces.family (domains hr) j))))

open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.Representation
local notation "P₀" => actualWPPeripheral g n hr
local notation "F₀" => actualWPStableFN g n hr 0 (fun _ => le_rfl)

open Function.Periodic
open scoped UpperHalfPlane


open Physical.Holonomy.Goldman.Periods.Filling
open WP.V5.Local.ConformalWitness.CuspDiskFamily

variable (ρ : CuspFamily hr) (F : ∀ y, Point ((domains hr).family j).family.prestable.curve →
  CompleteSurface (markedImage (ρ y)))

local notation "Γ₀" => (fun y => markedImage (ρ y))
local notation "φ₀" i => (fun (y : B₀) (w : ℂ) => F y ((L₁ i) (y, w)))

local notation "C₀" y => Pieces.curve (domains hr) j y
local notation "p₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable
  (StableMarkedFamilyOver.family (Pieces.family (domains hr) j)))
local notation "b₀" y => LocalChart.point (FramedChart.coordinates (domains hr j)) y
local notation "π₀" y => pullback.fst p₀ (b₀ y)


def PointedUniformizations : Prop :=
  ∀ᶠ y in 𝓝 x, ∃ (_ : Smooth ((domains hr).curve j y).prestable.projection),
    Uniformizes (j := j) ρ F y

def MovingCharts : Prop :=
  ∀ i, ∀ z ∈ ball (0 : ℂ) (S.disk i).small.r, ∀ᶠ p : B₀ × ℂ in 𝓝 (x, z),
    ¬ atMark S hx i p → InCharts Γ₀ (φ₀ i) p

theorem uniformized_family (hu : PointedUniformizations (x := x) (j := j) ρ F)
    (hc : MovingCharts S hx ρ F) : FilledCharts S hx ρ F := by
  intro i z hz
  have hs := S.regular_slices (comparisons hr) hx (dimension_succ hr)
    (atlas hr) (atlas (stable_succ hr))
  have hf := continuous_fst.tendsto (x, z)
  filter_upwards [hc i z hz, hf.eventually hu, hf.eventually hs,
    hf.eventually ((domains hr j).coordinates.isOpen.mem_nhds hx),
    (continuous_snd.tendsto (x, z)).eventually (isOpen_ball.mem_nhds hz)]
    with p hp hu' hs' hx' hz'
  obtain ⟨hm, he⟩ := hu'
  have ht := he.fibre S hx ρ F p.1 hs' hx' i hz'
  exact ⟨ht.1, ht.2, hp⟩

theorem uniformized_density (hu : PointedUniformizations (x := x) (j := j) ρ F)
    (hc : MovingCharts S hx ρ F) :
    PuncturedDensity S hx (markedDensity S hx ρ (orbitMap (j := j) ρ F)) :=
  filled_density S hx ρ F (uniformized_family S hx ρ F hu hc)

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
