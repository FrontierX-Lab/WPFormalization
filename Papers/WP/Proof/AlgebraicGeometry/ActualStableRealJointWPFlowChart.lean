import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowInverse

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


theorem inverse_chart (G : F₀) (h : u₀ G) {B : V × ℂ → place} {t : place → V × ℂ}
    (hB : (germ) B t (x, z)) (hv : v ∈ ball 0 (r i))
    (he : B (x, z) = (A x) ((p i) v)) :
    ∃ f : V × ℂ → ℂ, f (x, z) = v ∧
      ∀ᶠ q in 𝓝 (x, z), ContDiffAt ℝ ∞ f q ∧ G q.1 ((p i) (f q)) = B q := by
  obtain ⟨T,hT,ht,hg⟩ := local_identity hx S i G h hv
  have hn : ∀ᶠ q in 𝓝 (x,v), ContDiffAt ℝ ∞ (T ∘ s₀) q := by
    filter_upwards [continuousAt_snd.eventually (isOpen_ball.eventually_mem hv),
      (sample_smooth S i (q := (x,v)) hv).continuousAt.eventually
        hT.eventually_analyticAt] with q hq hq'
    exact (hq'.contDiffAt.restrict_scalars ℝ).comp q (sample_smooth S i hq)
  obtain ⟨e,he₀,he',he₁⟩ := smooth_local_inverse hn ht
  have he₂ : e (x,v) = (x,v) := (he' _).trans (Prod.ext rfl ht.self_of_nhds)
  have he₃ : (x,v) ∈ e.target := he₂ ▸ e.map_source he₀
  have he₄ : e.symm (x,v) = (x,v) :=
    (congrArg e.symm he₂.symm).trans (e.left_inv he₀)
  obtain ⟨ha,hv₀,hu⟩ := hB.transition (genuine hx S i hv).self_of_nhds
    (he.trans (through hx S i hv).symm)
  let D := (Q i) ∘ B
  let f := e.symm ∘ D
  have ht₀ : Tendsto D (𝓝 (x, z)) (𝓝 (x,v)) := hv₀ ▸ ha.continuousAt
  have hf : f (x, z) = (x,v) := (congrArg e.symm hv₀).trans he₄
  have ht₁ : Tendsto f (𝓝 (x, z)) (𝓝 (x,v)) := by
    have hc := (e.symm.continuousAt he₃).tendsto
    rw [he₄] at hc
    exact hc.comp ht₀
  refine ⟨Prod.snd ∘ f,congrArg Prod.snd hf,?_⟩
  filter_upwards [ha.eventually_analyticAt,hu,ht₀.eventually he₁,
    ht₀.eventually (e.open_target.eventually_mem he₃),ht₁.eventually hg]
    with q hq hq' hq₁ hq₂ hq₃
  have he₅ : (f q).1 = q.1 :=
    (congrArg Prod.fst ((he' (f q)).symm.trans (e.right_inv hq₂))).trans hq'.2
  refine ⟨contDiffAt_snd.comp q (hq₁.comp q (hq.contDiffAt.restrict_scalars ℝ)),?_⟩
  have hh : G (f q).1 ((p i) (f q).2) = B q := by
    rw [hq₃,← (show e (f q) = ((f q).1,T (s₀ (f q))) from he' _),
      show e (f q) = D q from e.right_inv hq₂]
    exact hq'.1
  rw [he₅] at hh; exact hh

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
