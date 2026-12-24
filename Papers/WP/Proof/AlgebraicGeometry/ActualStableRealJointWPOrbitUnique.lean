import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOrbitAtlas

/-! Intrinsic projective trace independence without chosen transition matrices or metrics. -/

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

theorem OrbitCharts.metric (h : OrbitCharts S hx a) :
    ∃ f, Develops χ₀ f ∧
      (∀ i z, locus χ₀ i z → Physical.Liouville.Charts (f i) (a i) (x, z)) ∧
      projectiveIntegral χ₀ a = integrated χ₀ f := by
  choose f hf he using fun i => disk_extension (a := a i) (h.1 i)
  have ha : ∀ i z, locus χ₀ i z → Physical.Liouville.Charts (f i) (a i) (x, z) :=
    fun i z hz => he i z (in_small S hx hz)
  exact ⟨f, ⟨hf, a, ha, h.overlap S hx⟩, ha, projective_integral hf ha⟩

theorem OrbitCharts.projective_unique (h : OrbitCharts S hx a) (h' : OrbitCharts S hx b) :
    projectiveIntegral χ₀ a = projectiveIntegral χ₀ b := by
  obtain ⟨f, hf, _, he⟩ := h.metric S hx
  obtain ⟨g, hg, _, he'⟩ := h'.metric S hx
  exact he.trans ((actual_trace S hx hf hg).trans he'.symm)

theorem OrbitCharts.log_unique (h : OrbitCharts S hx a) (h' : OrbitCharts S hx b)
    (i : Fin S.size) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) :
    poincareLog (a i) =ᶠ[𝓝 (x, z)] poincareLog (b i) := by
  obtain ⟨f, hf, ha, _⟩ := h.metric S hx
  obtain ⟨g, hg, hb, _⟩ := h'.metric S hx
  have hk := S.family_change (comparisons hr) hx (dimension_succ hr)
    (atlas hr) (atlas (stable_succ hr))
  have ht := small_locus S hk i hz
  exact (log_recovered (ha i z ht)).symm.trans
    ((developed_unique S hk hf hg i hz).trans (log_recovered (hb i z ht)))

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
