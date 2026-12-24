import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathCompare

/-! Every moving disk lift is locally a conformal postcomposition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set IsManifold
open scoped Manifold ContDiff Topology UpperHalfPlane MatrixGroups
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.CuspDiskFamily
open Collision (stable_succ dimension_succ)

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₊" => stable_succ hr
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "P₁" => actualWPPeripheral g n hr
local notation "SL₂" => SL(2, ℝ)

variable {j : Index (families (stable_succ hr))} {x : Model (WP.dimension g (n + 1))}
  (hx : x ∈ (domains (stable_succ hr) j).coordinates.domain)
  [Smooth ((domains (stable_succ hr)).curve j x).prestable.projection]
  (S : System (Drop.forget (stable_succ hr)) ((domains (stable_succ hr)).curve j x))
  (i k : Fin S.size) {z v : ℂ}
local notation "Y" => Pieces.curve (domains (stable_succ hr)) j x
local notation "X" => Surface (stable_succ hr) Y
local notation "V" => Model (WP.dimension g (n + 1))
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains (stable_succ hr)) j)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "place" => Point X₀
local notation "coords" => FramedChart.coordinates (domains (stable_succ hr) j)
local notation "π₀" => pullback.fst pr (LocalChart.point coords x)
local notation "p" i:max => parametrization (stable_succ hr) (S.disk i)
local notation "r" i:max => Disk.r (Disk.small (System.disk S i))
local notation "H" i:max => Patch.familyPoint (S.patch i) (comparisons (stable_succ hr)) hx
  (dimension_succ (stable_succ hr)) (atlas (stable_succ hr)) (atlas (stable_succ (stable_succ hr)))
local notation "Q" i:max => Patch.recover (S.patch i) (comparisons (stable_succ hr)) hx
  (dimension_succ (stable_succ hr)) (atlas (stable_succ hr)) (atlas (stable_succ (stable_succ hr)))
local notation "core" => (V × ℂ) × Model S.size
local notation "germ" => System.FamilyGerm (P := domains (stable_succ hr)) (j := j)

variable (I : Finset (Fin S.size)) (a : Fin S.size → Model (WP.dimension g (n + 1)) → ℂ)
local notation "F₀" => (V → X → place)

local notation "s₀" => sample S i
local notation "u₀" => Travels hx S Finset.univ

local notation "Z" y:max => Pieces.curve (domains (stable_succ hr)) j y
local notation "Y₁" y:max => Surface (stable_succ hr) (Z y)
local notation "A" y:max => above (hr := (stable_succ hr)) (j := j) (x := y)

local notation "G₀" y:max => sheet hr (Z y)

include hx in
theorem sheet_post {B : V × ℂ → place} {t : place → V × ℂ} {L F : ℂ → ℂ}
    (hc : ContinuousAt L z) (hz : L z ∈ 𝔻₀)
    (h : (germ) B t (x, F z))
    (he : ∀ᶠ u in 𝓝 z, B (x, F u) = (A x) ((G₀ x) (L u))) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K (F z) ∧ L =ᶠ[𝓝 z] K ∘ F := by
  obtain ⟨T⟩ := Drop.disk_system h₊ Y
  obtain ⟨l,w,hw,hw'⟩ := cover T ((G₀ x) (L z))
  let R := diskChart h₊ Y (T.disk l)
  have hw₀ : w ∈ R.target := ball_subset_ball (T.disk l).small_lt.le hw
  have hr₀ : (G₀ x) (L z) ∈ R.source := hw' ▸ R.map_target hw₀
  let f := R ∘ (G₀ x)
  have hf : f (L z) = w := by
    unfold f
    rw [Function.comp_apply,←hw']
    exact R.right_inv hw₀
  obtain ⟨ha,hd⟩ := sheet_regular hr Y (T.disk l) hz hr₀
  let Q' := (T.patch l).recover (comparisons h₊) hx (dimension_succ h₊) (atlas h₊)
    (atlas (stable_succ h₊))
  let a := fun u => (Q' (B (x,u))).2
  obtain ⟨hg,hg',_⟩ := h.transition (genuine hx T l hw).self_of_nhds
    (by rw [through hx T l hw,hw']; exact he.self_of_nhds)
  have had : AnalyticAt ℂ a (F z) :=
    analyticAt_snd.comp (hg.comp (analyticAt_const.prod analyticAt_id))
  have ha₀ : a (F z) = f (L z) := (congrArg Prod.snd hg').trans hf.symm
  refine ⟨_,(ha.analyticAt_localInverse hd).comp_of_eq had ha₀,?_⟩
  have hu := ((sheet_smooth hr Y hz).continuousAt.comp hc)
  have hv := (R.continuousAt hr₀).comp (f := (G₀ x) ∘ L) hu
  have ht : Tendsto (fun u => (x,f (L u))) (𝓝 z) (𝓝 (x,w)) := by
    rw [← hf]
    exact continuousAt_const.tendsto.prodMk_nhds hv.tendsto
  filter_upwards [he,ht.eventually (genuine hx T l hw).self_of_nhds.2.1,
    hu.eventually (R.open_source.eventually_mem hr₀),hu.eventually ((R.continuousAt hr₀).eventually
      (isOpen_ball.eventually_mem (show R ((G₀ x) (L z)) ∈ ball (0 : ℂ) (T.disk l).small.r by
        change f (L z) ∈ _
        rw [hf]; exact hw))),
    hc.eventually (ha.hasStrictDerivAt.eventually_left_inverse hd)] with u he' hg hu' ht' h₀
  have ha' : a (F u) = f (L u) := by
    have hk := through hx T l (z := f (L u)) ht'
    rw [show parametrization h₊ (T.disk l) (f (L u)) = (G₀ x) (L u) from R.left_inv hu'] at hk
    unfold a
    rw [he',← show _ = (A x) ((G₀ x) (L u)) from hk]
    exact congrArg Prod.snd hg
  rw [Function.comp_apply, Function.comp_apply, ha']
  exact h₀.symm

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
