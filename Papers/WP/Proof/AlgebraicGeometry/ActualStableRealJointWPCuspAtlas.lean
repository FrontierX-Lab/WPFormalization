import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLocalOrbit

/-! Complete cusps at the old markings, and local lifts elsewhere on the family. -/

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

def atMark (i : Fin S.size) (p : B₀ × ℂ) : Prop :=
  ∃ k, (L₁ i) p = (domains hr j).coordinates.point p.1 ≫
    ((domains hr).family j).family.prestable.marks k

def PuncturedDensity (f : Fin S.size → B₀ × ℂ → ℝ) : Prop :=
  ∃ (Γ : B₀ → Set SL(2, ℝ)) (Λ : B₀ → X₀ → Set ℂ),
    (∀ᶠ y in 𝓝 x, SingleOrbit Γ Λ y) ∧
    ∀ i, ∀ z ∈ ball (0 : ℂ) (S.disk i).small.r, ∀ᶠ p in 𝓝 (x, z),
      (atMark S hx i p → CompleteCusp (fun t => f i (p.1, t)) p.2) ∧
      (¬ atMark S hx i p → LocalLift Λ (L₁ i) (f i) p)

variable {f k : Fin S.size → Model (WP.dimension g n) × ℂ → ℝ}

theorem PuncturedDensity.compare (h : PuncturedDensity S hx f)
    (h' : PuncturedDensity S hx k) (i : Fin S.size)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) :
    ∀ᶠ p in 𝓝 (x, z), CuspPair (f i) (k i) p := by
  obtain ⟨_, _, _, hf⟩ := h
  obtain ⟨_, _, _, hg⟩ := h'
  filter_upwards [hf i z hz, hg i z hz] with p hp hp'
  by_cases hm : atMark S hx i p
  · exact Or.inr ⟨hp.1 hm, hp'.1 hm⟩
  exact Or.inl ⟨(hp.2 hm).regular, (hp'.2 hm).regular⟩

theorem PuncturedDensity.change (h : PuncturedDensity S hx f) (i l : Fin S.size)
    {z : ℂ} (hz : z ∈ ((χ₀).change i l).coord.source) :
    ∀ᶠ y in 𝓝 (x, z), let F := ((χ₀).change i l).F
      (atMark S hx i y → f i y = 0 ∧ f l (F y) = 0) ∧
      (¬ atMark S hx i y → Real.exp (f i y) =
        Real.exp (f l (F y)) * Complex.normSq (fibreDerivative F y)) := by
  obtain ⟨Γ, Λ, ho, hf⟩ := h
  let T := (χ₀).change i l
  have ha : AnalyticAt ℂ T.F (x, z) :=
    ((S.patch i).cross_overlap (S.patch l) (comparisons hr) hx (dimension_succ hr)
      (atlas hr) (atlas (stable_succ hr)) (System.Motion.expand i l hz).1).1
  have hp := S.family_position (comparisons hr) hx (dimension_succ hr)
    (atlas hr) (atlas (stable_succ hr)) i l hz
  have hb := hf l _ (T.coord.map_source hz).1
  rw [← T.fibre _ hz] at hb
  filter_upwards [ha.eventually_analyticAt, hp.eventuallyEq_nhds, hf i _ hz.1,
    ha.continuousAt.eventually hb, (continuous_fst.tendsto (x, z)).eventually ho.eventually_nhds]
    with y hF hL h₁ h₂ hor
  have hm : atMark S hx l (T.F y) ↔ atMark S hx i y := by
    unfold atMark
    rw [T.fst, show (L₁ l) (T.F y) = (L₁ i) y from hL.self_of_nhds]
  exact ⟨fun h => ⟨(h₁.1 h).1, (h₂.1 (hm.mpr h)).1⟩, fun h =>
    local_density T.fst hF hor hL (h₁.2 h) (h₂.2 (mt hm.mp h))⟩

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
