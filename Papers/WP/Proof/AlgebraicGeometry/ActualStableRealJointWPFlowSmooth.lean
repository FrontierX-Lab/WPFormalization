import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowRebase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowEquations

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


theorem plane_smooth_all (G : F₀) (h : u₀ G) {E : Cₛ ≃ₜ X} {F : ℍ ≃ₜ ℍ}
    {T₀ : SL₂} (hb₀ : Path.BasedPlane hr Y E F) (L : V → ℂ → ℂ)
    (hL : PlaneLift G (Path.plane hr Y E F T₀) L) (hz : z ∈ 𝔻₀)
    (hc₀ : Centered x L) :
    ∀ᶠ q in 𝓝 (x,z), ContDiffAt ℝ ∞ (Function.uncurry L) q := by
  let P := Path.plane hr Y E F T₀
  obtain ⟨l,w,hw,he⟩ := cover S (P z)
  obtain ⟨T,hT,ht,hg⟩ := local_identity hx S l G h hw
  let R := diskChart hr Y (S.disk l)
  let D := R ∘ P
  have hw' : w ∈ R.target := ball_subset_ball (S.disk l).small_lt.le hw
  have hp : P z ∈ R.source := he ▸ R.map_target hw'
  have he' : D z = w := by
    unfold D; rw [Function.comp_apply,←he]; exact R.right_inv hw'
  obtain ⟨hd,hder⟩ := plane_regular hr Y T₀ hb₀ (S.disk l) hz hp
  have hd : AnalyticAt ℂ D z := hd
  have hc : ContinuousAt P z := (plane_smooth hr Y T₀ hb₀ hz).continuousAt
  let A₀ : V →L[ℂ] core := ((ContinuousLinearMap.id ℂ V).prod 0).prod 0
  let b := fun v : ℂ => sample S l (0,v)
  have he₀ (y : V) (v : ℂ) : A₀ y + b v = sample S l (y,v) := by
    simp [A₀,b,sample]
  have ha : AnalyticAt ℂ T (A₀ x + b w) := he₀ x w ▸ hT
  have hb : ∀ᶠ v in 𝓝 w, ContDiffAt ℝ ∞ b v := by
    filter_upwards [isOpen_ball.eventually_mem hw] with v hv
    exact (sample_smooth S l (q := (0,v)) hv).comp v (contDiffAt_const.prodMk contDiffAt_id)
  have he₁ (y : V) (v : ℂ) : Beltrami.offset A₀ b T y v = T (sample S l (y,v)) := by
    rw [Beltrami.offset,he₀]
  apply hc₀.smooth_chart A₀ b T (plane_equations hx S G h hb₀ L hL) hz hd hder
  · rwa [he']
  · rwa [he']
  · rw [he']; simpa only [he₁] using ht
  have hp' : Tendsto (fun q : V × ℂ => (q.1,D q.2)) (𝓝 (x,z)) (𝓝 (x,w)) := by
    rw [←he']
    exact continuousAt_fst.tendsto.prodMk_nhds
      ((hd.continuousAt.comp (f := Prod.snd) (x := (x,z)) continuousAt_snd).tendsto)
  let f := fun q : V × ℂ => T (sample S l (q.1,D q.2))
  have hm : ∀ᶠ q in 𝓝 (x,z), G q.1 (P q.2) = (H l) (q.1,f q) := by
    filter_upwards [hp'.eventually hg,
      continuousAt_snd.eventually (hc.eventually (R.open_source.eventually_mem hp))]
      with q hg' hq'
    have hq₁ : (p l) (D q.2) = P q.2 := R.left_inv hq'
    rw [← hq₁]; exact hg'
  have hv : Tendsto (fun q : V × ℂ => (q.1,f q)) (𝓝 (x,z)) (𝓝 (x,w)) := by
    have h₁ := hT.continuousAt.comp (sample_smooth S l (q := (x,w)) hw).continuousAt
    have h₂ := h₁.tendsto
    rw [Function.comp_apply,ht.self_of_nhds] at h₂
    exact continuousAt_fst.tendsto.prodMk_nhds (h₂.comp hp')
  filter_upwards [hm.eventually_nhds,continuousAt_fst.eventually hL,
    continuousAt_snd.eventually (isOpen_ball.eventually_mem hz),
    hv.eventually (genuine hx S l hw)] with q hq hl hz' hq₁
  obtain ⟨_,⟨u,hu₀⟩,hY,E',F',T',h₁,hb',h₂⟩ := hl
  obtain ⟨hm,hh,_⟩ := homeo_at hu₀
  have h₀ : Tendsto (fun t => (q.1,t)) (𝓝 q.2) (𝓝 q) :=
    continuousAt_const.tendsto.prodMk_nhds continuousAt_id.tendsto
  have hs : Beltrami.offset A₀ b T q.1 ∘ D = fun t => f (q.1,t) := funext fun _ => he₁ _ _
  unfold Post; dsimp only; rw [hs]
  exact plane_post (T₀ := T') h₁ hb' (F := fun t => f (q.1,t))
    (hh.continuousAt (isOpen_ball.mem_nhds hz')) (hm hz') hq₁
    ((h₀.eventually hq).mono fun t ht' => ht'.symm.trans (h₂ t))

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
