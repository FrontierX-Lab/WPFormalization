import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusAcross

/-! A total-space inverse reads analytic families of affine points analytically. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Drop.Genus

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable
open Collision (stable_succ dimension_succ)

attribute [local instance] finiteType
open Surface.Variation
local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} {hr : 2 < 2 * g + n}

variable {j : Index (families hr)} {x : Model (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) j x
local notation "X" => Surface hr Y
local notation "V" => Model (WP.dimension g n)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains hr) j)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "place" => Point X₀
local notation "coords" => FramedChart.coordinates (domains hr j)
local notation "π₀" => pullback.fst pr (LocalChart.point coords x)

local notation "A" => V × ℂ
local notation "germ" => System.FamilyGerm (P := domains hr) (j := j)

theorem read_arc {B : A → place} {t : place → A} {p : A}
    (h : (germ) B t p) {U : Scheme.{0}} [IsAffine U] (u : U ⟶ X₀)
    {b : A × ℂ → Point U} (hb : AnalyticPoints b (p, (0 : ℂ)))
    (he : ∀ᶠ q in 𝓝 p, b (q, 0) ≫ u = B q)
    (hd : ∀ᶠ z in 𝓝 (p, (0 : ℂ)), b z ≫ u ≫ pr = (coords).point z.1.1) :
    ∃ f : A × ℂ → ℂ, AnalyticAt ℂ f (p, 0) ∧ ∀ᶠ q in 𝓝 p, f (q, 0) = q.2 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), B (q.1, f (q,w)) = b (q,w) ≫ u := by
  have hm : ContinuousAt (fun z : A × ℂ => z.1.1) (p, (0 : ℂ)) :=
    continuousAt_fst.comp continuousAt_fst
  let d := Module.finrank ℂ (A × ℂ)
  let e : (A × ℂ) ≃L[ℂ] Model d :=
    (Module.finBasis ℂ (A × ℂ)).equivFun.toContinuousLinearEquiv
  let k := e (p, 0)
  have hs : e.symm k = (p, 0) := e.symm_apply_apply _
  have hn := e.symm.continuous.tendsto k
  rw [hs] at hn
  have hc : AnalyticPoints (b ∘ e.symm) k := by
    filter_upwards [hn.eventually hb] with z hz c
    exact (hz c).comp (e.symm.analyticAt z)
  have hu : ∀ᶠ z in 𝓝 k, ((b ∘ e.symm) z ≫ u) ≫ pr ≫
      ((domains hr).family j).ground = 𝟙 _ := by
    filter_upwards [hn.eventually hd,
      hn.eventually (hm.eventually ((coords).isOpen.eventually_mem
        h.1.self_of_nhds.1))] with z hz hz'
    rw [Function.comp_apply, Category.assoc, ← Category.assoc u, ← Category.assoc (b _),
      hz]
    exact (coords).ground_eq hz'
  obtain ⟨a,ha,ha',hg⟩ := read_analytic h u hc (by rw [Function.comp_apply,hs,he.self_of_nhds]) hu
  have ht := ha.continuousAt.tendsto
  rw [ha'] at ht
  have ha₀ := ha.comp (e.analyticAt _)
  have hc' : ∀ᶠ z in 𝓝 (p, (0 : ℂ)), B (z.1.1, (a (e z)).2) = b z ≫ u ∧
      (a (e z)).1 = z.1.1 := by
    filter_upwards [(e.continuous.tendsto (p, 0)).eventually hg,hd,
      hm.eventually ((coords).isOpen.eventually_mem h.1.self_of_nhds.1),
      (ht.comp (e.continuous.tendsto (p, 0))).eventually h.1] with z hz hz' h₁ h₂
    rw [Function.comp_apply,e.symm_apply_apply] at hz
    have hy := (coords).injOn h₂.1 h₁ (h₂.2.symm.trans
      ((congrArg (fun p₀ => p₀ ≫ pr) hz).trans ((Category.assoc _ _ _).trans hz')))
    rw [← hy]
    exact ⟨hz,rfl⟩
  refine ⟨Prod.snd ∘ a ∘ e, analyticAt_snd.comp ha₀, ?_⟩
  have hs' : Tendsto (fun q : A => (q,(0 : ℂ))) (𝓝 p) (𝓝 (p, (0 : ℂ))) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [he,h.2.1,hs'.eventually hc'.eventually_nhds,
    ((ht.comp (e.continuous.tendsto (p,0))).comp hs').eventually h.2.1]
    with q hq hq' hq'' hy
  have hh := hq''.self_of_nhds
  have hu : B (a (e (q,0))) = B q := by
    have h' := hh.1
    rw [← hh.2] at h'
    exact h'.trans hq
  refine ⟨congrArg Prod.snd (show a (e (q,0)) = q from
    hy.symm.trans ((congrArg t hu).trans hq')), ?_⟩
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id |>.eventually hq'').mono fun _ h' => h'.1

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
