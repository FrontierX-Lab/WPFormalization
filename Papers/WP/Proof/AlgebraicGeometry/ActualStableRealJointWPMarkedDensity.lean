import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPActualFN

/-! Construct a complete density from maps to the actual marked quotient, using its cusp charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

variable (ρ : CuspFamily hr) (T : ∀ y, Point ((domains hr).family j).family.prestable.curve →
  OrbitSurface (markedImage (ρ y)))

local notation "Λ₀" => unmarkedLifts (j := j) ρ T

def RealizesLifts : Prop :=
  ∀ i, ∀ z ∈ ball (0 : ℂ) (S.disk i).small.r, ∀ᶠ p in 𝓝 (x, z),
    (¬ atMark S hx i p → AdmitsLift Λ₀ (L₁ i) p) ∧
    (atMark S hx i p → ∃ (Q : ℂ → ℂ) (P : SL(2, ℝ)) (t : ℝ),
      CuspCoordinate Q p.2 ∧ 0 < t ∧ ∀ᶠ w in 𝓝[≠] p.2,
        ¬ atMark S hx i (p.1, w) ∧ ∀ v : ℍ, qParam t v = Q w →
        projection (markedImage (ρ p.1)) (P • v) = T p.1 ((L₁ i) (p.1, w)))

def markedDensity (i : Fin S.size) : B₀ × ℂ → ℝ :=
  selectedLog Λ₀ (L₁ i)

theorem marked_density (h : RealizesLifts S hx ρ T) :
    PuncturedDensity S hx (markedDensity S hx ρ T) := by
  have ho := unmarked_orbit (j := j) ρ T
  refine ⟨deckMatrices ρ, Λ₀, Eventually.of_forall ho, ?_⟩
  intro i z hz
  filter_upwards [(h i z hz).eventually_nhds] with p hp
  refine ⟨fun hm => ?_, fun hn =>
    selected_lift (Eventually.of_forall ho) (hp.self_of_nhds.1 hn)⟩
  obtain ⟨Q, P, t, hQ, ht, he⟩ := hp.self_of_nhds.2 hm
  apply selected_cusp (ho p.1)
  refine ⟨unmarked_empty S hx ρ T i hm, Q, P, t, hQ, ht, ?_⟩
  have hy : Tendsto (fun w => (p.1, w)) (𝓝 p.2) (𝓝 p) :=
    (continuous_const.prodMk continuous_id).tendsto _
  filter_upwards [he, (hy.eventually hp).filter_mono nhdsWithin_le_nhds] with w hw hw'
  refine ⟨hw'.1 hw.1, fun v hv => ?_⟩
  exact ⟨⟨P • v, rfl, hw.2 v hv⟩, fun l hl => hw.1 ⟨l, hl⟩⟩

theorem marked_density_unique {ρ' : CuspFamily hr}
    {T' : ∀ y, X₀ → OrbitSurface (markedImage (ρ' y))}
    (h : RealizesLifts S hx ρ T) (h' : RealizesLifts S hx ρ' T') (i : Fin S.size) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) :
    markedDensity S hx ρ T i =ᶠ[𝓝 (x, z)] markedDensity S hx ρ' T' i :=
  PuncturedDensity.unique S hx (marked_density S hx ρ T h) (marked_density S hx ρ' T' h') i hz

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
