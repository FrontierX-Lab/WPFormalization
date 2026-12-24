import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusArc

/-! Normalize a family of transverse arcs in a moving disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ hr
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g n
local notation "d₅" => WP.dimension g (n + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families hr)}
    {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "Fr" p:max => Surface.fibreFrame
  (LocalChart.point (FramedChart.coordinates ((Q₅) (Patch.i (D)))) ((L) p))
  (FramedChart.frames ((Q₅) (Patch.i (D))) 0)

open Surface.Variation Deligne
local notation "X" q:max => Pieces.curve (domains hr) i (Prod.fst q)
local notation "K" => Patch.recover (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "J" => Patch.i (D)
local notation "F" => forget hr
local notation "A" => Arrow.branch (Patch.gate (D) R₄ hx)
local notation "T" p:max => Projection.onChart (forget hr) (J) ((L) p)
local notation "π₀" q:max => pullback.fst pr (LocalChart.point coords (Prod.fst q))
local notation "fst₁" q:max => pullback.fst
  (PointedPrestableFamily.projection
    (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Pieces.family (Q₅) (J)))))
  (LocalChart.point (FramedChart.coordinates ((Q₅) (J))) ((L) q))


set_option maxHeartbeats 800000 in
-- Both contracted points and the vertical arc use the very same change of chart.
theorem arcs {p : B} (h : ∀ᶠ q in 𝓝 p, Covers hx S k q)
    (h₀ : System.FamilyGerm (P := domains hr) (j := i) (H) (K) p)
    (hl : AnalyticAt ℂ (L) p) :
    ∃ (c : B → ℂ) (f : B × ℂ → ℂ), AnalyticAt ℂ c p ∧ AnalyticAt ℂ f (p, 0) ∧
      ∀ᶠ q in 𝓝 p, ∀ [Smooth (X q).prestable.projection], offSection hx S k q →
        ArcOn hx S k q (c q) (fun w => f (q,w)) := by
  have hp := h.self_of_nhds
  have hu := ((select hr).choose (J)).inside hp.1
  obtain ⟨M,hM,u,b,c,hc,hb,hb',hb₀,hs⟩ := scalar_family hr (j := (J)) hu
  let t := fun v : B × ℂ => ((L) v.1, v.2)
  have ht₁ : AnalyticAt ℂ ((L) ∘ Prod.fst) (p,(0 : ℂ)) :=
    hl.comp (f := Prod.fst) (x := (p,(0 : ℂ))) analyticAt_fst
  have ht : AnalyticAt ℂ t (p, (0 : ℂ)) := ht₁.prod analyticAt_snd
  have hba : AnalyticPoints (b ∘ t) (p,(0 : ℂ)) := by
    filter_upwards [ht.eventually_analyticAt,ht.continuousAt.eventually hb] with z hz h' e
    exact (h' e).comp hz
  obtain ⟨U,hU,v,a,ha,he⟩ := over_pair (D) R₄ hx u hba ht₁
    hp.1 hp.2.2.1 (ht.continuousAt.eventually hb')
  have hq : Tendsto (fun q : B => (q,(0 : ℂ))) (𝓝 p) (𝓝 (p, (0 : ℂ))) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he₀ : ∀ᶠ q in 𝓝 p, a (q, 0) ≫ v = (H) q := by
    filter_upwards [h,hq.eventually he,hl.continuousAt.eventually hb₀] with q hq' h' h''
    have e := h'.2 hq'.1 hq'.2.2.1 hq'.2.2.2 ((G q).prestable.marks 0)
      ((G q).prestable.section_eq 0)
      ((cartesianMarks_fst _ _ _ ((Q₅).family (J)).family.prestable.section_eq 0).trans h''.symm)
    rw [← e]
    exact via_point (D) R₄ hx hq'.1 hq'.2.1 hq'.2.2.1 hq'.2.2.2
  have he' : ∀ᶠ z in 𝓝 (p, (0 : ℂ)), a z ≫ v ≫ pr = (coords).point z.1.1 := by
    filter_upwards [he, (continuous_fst.tendsto (p, (0 : ℂ))).eventually h] with z hz hz'
    exact hz.1.trans (congrArg (coords).point hz'.2.2.2)
  obtain ⟨f,hf,hf'⟩ := read_arc h₀ v ha he₀ he'
  refine ⟨c ∘ (L),f,hc.comp hl,hf,?_⟩
  filter_upwards [h,hq.eventually he.eventually_nhds,hl.continuousAt.eventually hs,hf',
    hq.eventually hf.eventually_analyticAt] with q hq' h' hs' hy ht' hsm ho
  have hh : Smooth (G q).prestable.projection := by
    have hw : Patch.observes (j := i) (forget hr) (J) ((L) q) q.1 ((H) q) :=
      ⟨hq'.1,_,via_point (D) R₄ hx hq'.1 hq'.2.1 hq'.2.2.1 hq'.2.2.2⟩
    have h' := (observed_valid hw ho).2
    rw [ContinuousLinearEquiv.apply_symm_apply] at h'
    exact h'
  obtain ⟨m,hm⟩ := arc_map hx S k hq' ho
  obtain ⟨A',l,t',hz,hg,hd,hp'⟩ := hs'
  refine ⟨hh,m,A',l,t',hz,hg,hd,hy.1,ht'.comp (analyticAt_const.prod analyticAt_id),?_⟩
  have hr' := hg.continuousAt.tendsto
  rw [hz] at hr'
  have hw : Tendsto (fun w : ℂ => (q,w)) (𝓝 0) (𝓝 (q, (0 : ℂ))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hp',hy.2,hw.eventually h',
    hr'.eventually (closedBall_mem_nhds _ A'.D.pos)] with w hw' hy' he'' ht''
  rw [hy',hm]
  exact he''.2 hq'.1 hq'.2.2.1 hq'.2.2.2 _ (A'.D.ground_eq ht'') hw'

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
