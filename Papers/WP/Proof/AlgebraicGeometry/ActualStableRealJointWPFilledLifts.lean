import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledMotion

/-! Local uniformization in actual filled quotient charts produces the required lifts. -/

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

def FilledCharts : Prop :=
  ∀ i, ∀ z ∈ ball (0 : ℂ) (S.disk i).small.r, ∀ᶠ p : B₀ × ℂ in 𝓝 (x, z),
    Conformal (Γ₀ p.1) ((φ₀ i) p.1) p.2 ∧
    (Ordinary (Γ₀ p.1) ((φ₀ i) p.1 p.2) ↔ ¬ atMark S hx i p) ∧
    (¬ atMark S hx i p → InCharts Γ₀ (φ₀ i) p)

def orbitMap (y : B₀) : X₀ → OrbitSurface (Γ₀ y) := Filling.read (Γ₀ y) ∘ F y

theorem filled_lifts (h : FilledCharts S hx ρ F) :
    RealizesLifts S hx ρ (orbitMap (j := j) ρ F) := by
  intro i z hz
  filter_upwards [(h i z hz).eventually_nhds] with p hp
  have hi := hp.self_of_nhds
  constructor
  · intro hn
    obtain ⟨a, ha⟩ := moving_branch Γ₀ (φ₀ i) (hi.2.2 hn) (hp.mono fun _ hv => hv.1)
    refine ⟨a, ?_⟩
    filter_upwards [ha, hp] with v hv hv'
    exact ⟨hv.1, hv.2.2, fun k he => hv'.2.1.mp hv.2.1 ⟨k, he⟩⟩
  · intro hm
    obtain ⟨Q, A, t, hQ, ht, hw⟩ := centre_project (Γ₀ p.1)
      (f := (φ₀ i) p.1) (z := p.2) hi.1 (fun he => hi.2.1.mp he hm)
    refine ⟨Q, A, t, hQ, ht, ?_⟩
    have hy : Tendsto (fun w => (p.1, w)) (𝓝 p.2) (𝓝 p) :=
      (continuous_const.prodMk continuous_id).tendsto _
    filter_upwards [hw, (hy.eventually hp).filter_mono nhdsWithin_le_nhds] with v hv hv'
    exact ⟨hv'.2.1.mp hv.1, hv.2⟩

theorem filled_density (h : FilledCharts S hx ρ F) :
    PuncturedDensity S hx (markedDensity S hx ρ (orbitMap (j := j) ρ F)) :=
  marked_density S hx ρ _ (filled_lifts S hx ρ F h)

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
