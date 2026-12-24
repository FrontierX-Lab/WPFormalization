import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathScalar

/-! Align the total analytic chart with the normalized cotangent direction. -/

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

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections
open WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Retained Deligne.Retained.Valuation
open MarkDisk
local notation "ε" => actualMarkedOpenEvaluation

local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (base))
local notation "fr" => FramedChart.frames (domains h₊ j) 0
local notation "frame" y:max => fibreFrame (LocalChart.point coords y) fr
local notation "π" y:max => pullback.fst pr (LocalChart.point coords y)

omit [Smooth ((domains (stable_succ hr)).curve j x).prestable.projection]

set_option maxHeartbeats 560000 in
-- Both the total-space and the fibrewise charts project through the cartesian marking.
theorem aligned {B : V × ℂ → place} {t : place → V × ℂ} {a' : V → ℂ}
    (h : (germ) B t (x, 0)) (ha : AnalyticAt ℂ a' x) (ha₀ : a' x = 0)
    (he : ∀ᶠ y in 𝓝 x, B (y, a' y) = (coords).point y ≫ (mark) 0) :
    ∃ f : V × ℂ → ℂ, AnalyticAt ℂ f (x, 0) ∧
      ∀ᶠ y in 𝓝 x, ∀ [Smooth (Z y).prestable.projection], f (y, 0) = 0 ∧
        ∃ (A' : AtMark (Z y)) (l : Retained.Chart (Z y) 0) (b : ℂ → ℂ),
          b 0 = 0 ∧ AnalyticAt ℂ b 0 ∧ deriv b 0 * A'.frameValue l (frame y) = 1 ∧
          ∀ᶠ z in 𝓝 0, A'.D.point (b z) ≫ π y = B (y, a' y + f (y, z)) := by
  obtain ⟨M,hM,u,b,c,hc,hb,hp,hb₀,hs⟩ := scalar_family hr (j := j) h.1.self_of_nhds.1
  have h₀ : b (x,0) ≫ u = B (x,0) := by
    have h' := he.self_of_nhds
    rw [ha₀] at h'
    exact hb₀.self_of_nhds.trans h'.symm
  obtain ⟨F,hF,hF₀,hF'⟩ := read_total hr h u hb h₀ hp
  let W := fun q : V × ℂ => (q.1, c q.1 * q.2)
  have hw : AnalyticAt ℂ W (x,0) :=
    analyticAt_fst.prod ((hc.comp (f := Prod.fst) analyticAt_fst).mul analyticAt_snd)
  have hw₀ : W (x,0) = (x,0) := by simp [W]
  let f := fun q : V × ℂ => (F (W q)).2 - a' q.1
  have hf : AnalyticAt ℂ f (x,0) :=
    (analyticAt_snd.comp (hF.comp_of_eq hw hw₀)).sub
      (ha.comp (f := Prod.fst) analyticAt_fst)
  have hq := (hF.comp_of_eq hw hw₀).continuousAt.tendsto
  rw [Function.comp_apply,hw₀,hF₀] at hq
  have hk := hw.continuousAt.tendsto
  rw [hw₀] at hk
  have ht := (analyticAt_id.prod ha).continuousAt.tendsto
  rw [ha₀] at ht
  refine ⟨f,hf,?_⟩
  have hd : ContinuousAt (fun y => (y,(0 : ℂ))) x := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hs,hb₀,he,ht.eventually h.2.1,
    hd.eventually (hq.eventually h.2.1),
    hd.eventually (eventually_eventually_nhds.mpr (hk.eventually hF'))]
    with y hy h₁ h₂ h₃ h₄ h₅
  intro hY
  obtain ⟨A',l,s,hz,hb',hm,hu⟩ := hy
  have hG : B (F (W (y,0))) = B (y,a' y) := by
    rw [h₅.self_of_nhds.1,show W (y,0) = (y,0) by simp [W],h₁,h₂]
  have hF₁ : F (W (y,0)) = (y,a' y) := h₄.symm.trans ((congrArg t hG).trans h₃)
  have hc' : HasDerivAt (fun z : ℂ => c y * z) (c y) 0 :=
    (hasDerivAt_id' (0 : ℂ)).const_mul (c y) |>.congr_deriv (mul_one _)
  have hc₀ : c y * 0 = 0 := mul_zero _
  have ht' : AnalyticAt ℂ s (c y * 0) := hc₀.symm ▸ hb'
  refine ⟨by simp only [f,hF₁,sub_self],A',l,s ∘ (fun z => c y * z),?_,
    ht'.comp (analyticAt_const.mul analyticAt_id),?_,?_⟩
  · rw [Function.comp_apply,hc₀,hz]
  · rw [deriv_comp 0 ht'.differentiableAt hc'.differentiableAt,hc'.deriv,hc₀]
    rw [← hm]
    ring
  have hn := hc'.continuousAt.tendsto
  rw [hc₀] at hn
  filter_upwards [hn.eventually hu,
    (continuousAt_const.prodMk continuousAt_id).eventually h₅] with z hv hv'
  rw [Function.comp_apply,hv,← show B (F (W (y,z))) = b (y, c y * z) ≫ u from hv'.1]
  congr 1
  exact Prod.ext hv'.2 (by simp [f])

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
