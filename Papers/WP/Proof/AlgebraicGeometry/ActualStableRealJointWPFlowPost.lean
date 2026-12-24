import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowPlane
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowFamily

/-! Local analytic inverses of the uniformizing projection in any family chart. -/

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

include hx in
theorem plane_post {E : Cₛ ≃ₜ X} {U : ℍ ≃ₜ ℍ} {T₀ : SL₂}
    (hb : Path.BasedPlane hr Y E U) {B : V × ℂ → place} {t : place → V × ℂ} {L F : ℂ → ℂ}
    (hc : ContinuousAt L z) (hz : L z ∈ 𝔻₀)
    (h : (germ) B t (x, F z))
    (he : ∀ᶠ u in 𝓝 z, B (x, F u) = (A x) ((Path.plane hr Y E U T₀) (L u))) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K (F z) ∧ L =ᶠ[𝓝 z] K ∘ F := by
  obtain ⟨T⟩ := Drop.disk_system hr Y
  obtain ⟨l,w,hw,hw'⟩ := cover T ((Path.plane hr Y E U T₀) (L z))
  let R := diskChart hr Y (T.disk l)
  have hw₀ : w ∈ R.target := ball_subset_ball (T.disk l).small_lt.le hw
  have hr₀ : (Path.plane hr Y E U T₀) (L z) ∈ R.source := hw' ▸ R.map_target hw₀
  let f := R ∘ (Path.plane hr Y E U T₀)
  have hf : f (L z) = w := by
    unfold f
    rw [Function.comp_apply,←hw']
    exact R.right_inv hw₀
  obtain ⟨ha,hd⟩ := plane_regular hr Y T₀ hb (T.disk l) hz hr₀
  let Q' := (T.patch l).recover (comparisons hr) hx (dimension_succ hr) (atlas hr)
    (atlas (stable_succ hr))
  let a := fun u => (Q' (B (x,u))).2
  obtain ⟨hg,hg',_⟩ := h.transition (genuine hx T l hw).self_of_nhds
    (by rw [through hx T l hw,hw']; exact he.self_of_nhds)
  have had : AnalyticAt ℂ a (F z) :=
    analyticAt_snd.comp (hg.comp (analyticAt_const.prod analyticAt_id))
  have ha₀ : a (F z) = f (L z) := (congrArg Prod.snd hg').trans hf.symm
  refine ⟨_,(ha.analyticAt_localInverse hd).comp_of_eq had ha₀,?_⟩
  have hu := ((plane_smooth hr Y T₀ hb hz).continuousAt.comp hc)
  have hv := (R.continuousAt hr₀).comp (f := (Path.plane hr Y E U T₀) ∘ L) hu
  have ht : Tendsto (fun u => (x,f (L u))) (𝓝 z) (𝓝 (x,w)) := by
    rw [← hf]
    exact continuousAt_const.tendsto.prodMk_nhds hv.tendsto
  filter_upwards [he,ht.eventually (genuine hx T l hw).self_of_nhds.2.1,
    hu.eventually (R.open_source.eventually_mem hr₀),hu.eventually ((R.continuousAt hr₀).eventually
      (isOpen_ball.eventually_mem (show R ((Path.plane hr Y E U T₀) (L z)) ∈
        ball (0 : ℂ) (T.disk l).small.r by
        change f (L z) ∈ _
        rw [hf]; exact hw))),
    hc.eventually (ha.hasStrictDerivAt.eventually_left_inverse hd)] with u he' hg hu' ht' h₀
  have ha' : a (F u) = f (L u) := by
    have hk := through hx T l (z := f (L u)) ht'
    rw [show parametrization hr (T.disk l) (f (L u)) = (Path.plane hr Y E U T₀) (L u)
      from R.left_inv hu'] at hk
    unfold a
    rw [he',← show _ = (A x) ((Path.plane hr Y E U T₀) (L u)) from hk]
    exact congrArg Prod.snd hg
  rw [Function.comp_apply, Function.comp_apply, ha']
  exact h₀.symm

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
