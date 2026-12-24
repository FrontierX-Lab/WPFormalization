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


theorem plane_quiet (G : F₀) (h : u₀ G) {E : Cₛ ≃ₜ X} {F : ℍ ≃ₜ ℍ}
    {T₀ : SL₂} (hb₀ : Path.BasedPlane hr Y E F) (L : V → ℂ → ℂ)
    (hL : PlaneLift G (Path.plane hr Y E F T₀) L) (hz : z ∈ 𝔻₀)
    (hu : Quiet S (Path.plane hr Y E F T₀ z)) :
    ∀ᶠ q : V × ℂ in 𝓝 (x,z), DifferentiableAt ℂ (L q.1) q.2 := by
  let P := Path.plane hr Y E F T₀
  obtain ⟨l,w,hw,he⟩ := cover S (P z)
  obtain ⟨T,hT,ht,hg⟩ := local_identity hx S l G h hw
  let R := diskChart hr Y (S.disk l)
  let D := R ∘ P
  have hw' : w ∈ R.target := ball_subset_ball (S.disk l).small_lt.le hw
  have hp : P z ∈ R.source := he ▸ R.map_target hw'
  have he' : D z = w := by
    unfold D; rw [Function.comp_apply,←he]; exact R.right_inv hw'
  obtain ⟨hd,_⟩ := plane_regular hr Y T₀ hb₀ (S.disk l) hz hp
  have hd : AnalyticAt ℂ D z := hd
  have hc : ContinuousAt P z := (plane_smooth hr Y T₀ hb₀ hz).continuousAt
  let b := fun q : V × ℂ => ((q.1,D q.2), weights S (P z))
  let f := T ∘ b
  have hd' : AnalyticAt ℂ (fun q : V × ℂ => D q.2) (x,z) :=
    hd.comp (f := fun q : V × ℂ => q.2) (x := (x,z)) analyticAt_snd
  have ha : AnalyticAt ℂ f (x,z) := hT.comp_of_eq (f := b)
    ((analyticAt_fst.prod hd').prod
      (show AnalyticAt ℂ (fun _ : V × ℂ => weights S (P z)) (x,z) from analyticAt_const))
    (Prod.ext (Prod.ext rfl he') (congrArg (weights S) he.symm))
  have hf : f (x,z) = w := by
    unfold f b; rw [Function.comp_apply,he',←he]; exact ht.self_of_nhds
  have ht' : Tendsto (fun q : V × ℂ => (q.1,D q.2)) (𝓝 (x,z)) (𝓝 (x,w)) := by
    rw [←he']
    exact (continuousAt_fst.prodMk hd'.continuousAt).tendsto
  have hm : ∀ᶠ q in 𝓝 (x,z), G q.1 (P q.2) = (H l) (q.1,f q) := by
    filter_upwards [ht'.eventually hg,continuousAt_snd.eventually (hc.eventually hu),
      continuousAt_snd.eventually (hc.eventually (R.open_source.eventually_mem hp))]
      with q hg' hq hq'
    have hq₁ : (p l) (D q.2) = P q.2 := R.left_inv hq'
    have hq₂ : f q = T (sample S l (q.1,D q.2)) :=
      congrArg T (Prod.ext rfl (hq.symm.trans (congrArg (weights S) hq₁.symm)))
    rw [hq₂,← hq₁]; exact hg'
  have hv : Tendsto (fun q : V × ℂ => (q.1,f q)) (𝓝 (x,z)) (𝓝 (x,w)) := by
    rw [←hf]; exact (continuousAt_fst.prodMk ha.continuousAt).tendsto
  filter_upwards [hm.eventually_nhds,continuousAt_fst.eventually hL,
    ha.eventually_analyticAt,continuousAt_snd.eventually (isOpen_ball.eventually_mem hz),
    hv.eventually (genuine hx S l hw)] with q hq hl hq' hz' hq₁
  obtain ⟨_,⟨u,hu₀⟩,hY,E',F',T',h₁,hb',h₂⟩ := hl
  obtain ⟨hm,hh,_⟩ := homeo_at hu₀
  have h₀ : Tendsto (fun t => (q.1,t)) (𝓝 q.2) (𝓝 q) :=
    continuousAt_const.tendsto.prodMk_nhds continuousAt_id.tendsto
  obtain ⟨B,hB,hB'⟩ := plane_post (T₀ := T') h₁ hb' (F := fun t => f (q.1,t))
    (hh.continuousAt (isOpen_ball.mem_nhds hz')) (hm hz') hq₁
    ((h₀.eventually hq).mono fun t ht' => ht'.symm.trans (h₂ t))
  have hu' : DifferentiableAt ℂ (fun t => f (q.1,t)) q.2 :=
    hq'.differentiableAt.comp q.2 (g := f) (f := fun t => (q.1,t))
      (differentiableAt_const _ |>.prodMk differentiableAt_id)
  exact (hB.differentiableAt.comp q.2 (f := fun t => f (q.1,t)) hu').congr_of_eventuallyEq hB'

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
