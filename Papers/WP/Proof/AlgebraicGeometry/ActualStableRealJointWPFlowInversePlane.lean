import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowChart

/-! The Beltrami coefficient for a motion of the uniformizing disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable IsManifold
open Collision (stable_succ dimension_succ)

attribute [local instance] finiteType
local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} {hr : 2 < 2 * g + n}

variable {j : Index (families hr)} {x : Model (WP.dimension g n)}
  (hx : x ∈ (domains hr j).coordinates.domain)
  [Smooth ((domains hr).curve j x).prestable.projection]
  (S : System (Drop.forget hr) ((domains hr).curve j x))
  (i k : Fin S.size) {z v : ℂ}
local notation "Y" => Pieces.curve (domains hr) j x
local notation "X" => Surface hr Y
local notation "V" => Model (WP.dimension g n)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains hr) j)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "place" => Point X₀
local notation "coords" => FramedChart.coordinates (domains hr j)
local notation "π₀" => pullback.fst pr (LocalChart.point coords x)
local notation "p" i:max => parametrization hr (S.disk i)
local notation "r" i:max => Disk.r (Disk.small (System.disk S i))
local notation "H" i:max => Patch.familyPoint (S.patch i) (comparisons hr) hx
  (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))
local notation "Q" i:max => Patch.recover (S.patch i) (comparisons hr) hx
  (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))
local notation "core" => (V × ℂ) × Model S.size
local notation "germ" => System.FamilyGerm (P := domains hr) (j := j)

variable (I : Finset (Fin S.size)) (a : Fin S.size → Model (WP.dimension g n) → ℂ)
local notation "F₀" => (V → X → place)

local notation "s₀" => sample S i
local notation "u₀" => Travels hx S Finset.univ

local notation "Z" y:max => Pieces.curve (domains hr) j y
local notation "Y₁" y:max => Surface hr (Z y)
local notation "A" y:max => above (hr := hr) (j := j) (x := y)

open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open Surface.Path
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "R₀" => actualWPReference g n hr
local notation "Cₛ" => CompleteSurface (Subtype.val (R₀))
local notation "SL₂" => SL(2, ℝ)


theorem inverse_plane (G : F₀) (h : u₀ G) {B : V × ℂ → place} {t : place → V × ℂ}
    (hB : (germ) B t (x, z)) {E : Cₛ ≃ₜ X} {F : ℍ ≃ₜ ℍ} {T₀ : SL₂}
    (hb : Path.BasedPlane hr Y E F) (hv : v ∈ 𝔻₀)
    (he : B (x, z) = (A x) (Path.plane hr Y E F T₀ v)) :
    ∃ f : V × ℂ → ℂ, f (x, z) = v ∧
      ∀ᶠ q in 𝓝 (x, z), ContDiffAt ℝ ∞ f q ∧
        G q.1 (Path.plane hr Y E F T₀ (f q)) = B q := by
  let P := Path.plane hr Y E F T₀
  obtain ⟨l,w,hw,he'⟩ := cover S (P v)
  obtain ⟨f,hf,hq⟩ := inverse_chart hx S l G h hB hw (he.trans (congrArg (A x) he'.symm))
  let R := diskChart hr Y (S.disk l)
  let D := R ∘ P
  have hw' : w ∈ R.target := ball_subset_ball (S.disk l).small_lt.le hw
  have hp : P v ∈ R.source := he' ▸ R.map_target hw'
  have hd₀ : D v = w := by
    unfold D; rw [Function.comp_apply,←he']; exact R.right_inv hw'
  obtain ⟨hd,hder⟩ := plane_regular hr Y T₀ hb (S.disk l) hv hp
  have hd : AnalyticAt ℂ D v := hd
  have hder : deriv D v ≠ 0 := hder
  let L := HasStrictDerivAt.localInverse D (deriv D v) v hd.hasStrictDerivAt hder
  have hl : AnalyticAt ℂ L (D v) := hd.analyticAt_localInverse hder
  have hi : L (D v) = v := (hd.hasStrictDerivAt.eventually_left_inverse hder).self_of_nhds
  have hi' : ∀ᶠ u in 𝓝 (D v), D (L u) = u := hd.hasStrictDerivAt.eventually_right_inverse hder
  have hc : ContinuousAt P v := (plane_smooth hr Y T₀ hb hv).continuousAt
  have ht : Tendsto f (𝓝 (x,z)) (𝓝 (D v)) := by
    rw [hd₀, ←hf]; exact hq.self_of_nhds.1.continuousAt
  have ht' : Tendsto (L ∘ f) (𝓝 (x,z)) (𝓝 v) := by
    have h' := hl.continuousAt.tendsto.comp ht
    rwa [hi] at h'
  refine ⟨L ∘ f,by rw [Function.comp_apply,hf,←hd₀,hi],?_⟩
  filter_upwards [hq,ht.eventually hl.eventually_analyticAt,ht.eventually hi',
    ht'.eventually (hc.eventually (R.open_source.eventually_mem hp))] with q hq' hl' hi₀ hp'
  refine ⟨(hl'.contDiffAt.restrict_scalars ℝ).comp q hq'.1,?_⟩
  have hs : (p l) (D (L (f q))) = P (L (f q)) := R.left_inv hp'
  rw [hi₀] at hs
  exact (congrArg (G q.1) hs.symm).trans hq'.2

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
