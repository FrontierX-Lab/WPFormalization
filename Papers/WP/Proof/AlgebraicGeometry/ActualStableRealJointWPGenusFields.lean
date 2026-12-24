import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureSplit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourResidual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspSubGreen

/-! A neighbourhood of each mark disjoint from every other patch. -/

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

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog (markedMetric h₄) hx S k
local notation "w₄" => leafWeight (markedMetric h₄) hx S k


variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "L₁" => Patch.sheet (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H₁" => Patch.familyPoint (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "w₁" => leafWeight (markedMetric h₄) hx S l
local notation "φ₁" => leafLog (markedMetric h₄) hx S l

section
omit [Smooth ((domains hr).curve i x).prestable.projection] in
theorem mark_alone (t : Fin n) (hm : (S.disk k).point 0 = (Y).prestable.marks t) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ l, l ≠ k →
      z ∉ ((S.disk k).small.change (S.disk l).small).source := by
  let _ := (Y).prestable.proper
  apply eventually_all.mpr
  intro l
  by_cases h : l = k
  · exact Eventually.of_forall fun _ hn => (hn h).elim
  have hs : ∀ y ∈ closedBall (0 : ℂ) (S.disk l).r,
      (S.disk k).point 0 ≠ (S.disk l).point y := by
    intro y hy he
    have hy' := (S.patch l).isolated y hy t (he.symm.trans hm)
    subst y
    exact h (S.distinct he.symm)
  have ha := (S.disk k).avoid (S.disk l) (mem_closedBall_self (S.disk k).pos.le)
    (isCompact_closedBall _ _) (Subset.rfl) hs
  filter_upwards [ha] with z hz _ ho
  obtain ⟨hw, he⟩ := (S.disk k).moves (S.disk l) (Motion.expand k l ho).1
  exact hz _ (ball_subset_closedBall hw) he

theorem cover_self (hz : z ∈ ball (0 : ℂ) (S.disk k).r) :
    ((χ₄).change k k).F =ᶠ[𝓝 (x, z)] id := by
  have ht := ball_subset_closedBall hz
  filter_upwards [(D).cross_near (D) R₄ hx D₄ (atlas h₄) (atlas h₅) ht ht rfl,
    (D).recover_near R₄ hx D₄ (atlas h₄) (atlas h₅) ht] with p hp hq
  exact hp.symm.trans hq

end

/- Extend smooth germs agreeing away from the marked disk centres to a relative field. -/
section
theorem patch_field (f : Fin S.size → B → ℝ)
    (hf : ∀ a z, z ∈ closedBall (0 : ℂ) (S.disk a).r →
      ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ (f a) p)
    (he : ∀ a b, a ≠ b → ∀ z ∈ ((χ₄).change a b).coord.source,
      f a =ᶠ[𝓝 (x, z)] f b ∘ ((χ₄).change a b).F) :
    ∃ s : Relative.Field (χ₄), ∀ a z, z ∈ closedBall (0 : ℂ) (S.disk a).r →
      s.val a =ᶠ[𝓝 (x, z)] f a := by
  have aux (a : Fin S.size) : ∃ g : B → ℝ, ContDiff ℝ ∞ g ∧
      ∀ z ∈ closedBall (0 : ℂ) (S.disk a).r, g =ᶠ[𝓝 (x, z)] f a := by
    have hc := (isCompact_singleton (x := x)).prod (isCompact_closedBall (0 : ℂ) (S.disk a).r)
    obtain ⟨g, hg, _, heq⟩ := Relative.local_extension hc (f a) (by
      rintro ⟨w, z⟩ ⟨hw, hz⟩
      change w = x at hw
      subst w
      exact hf a z hz)
    exact ⟨g, hg, fun z hz => heq _ ⟨rfl, hz⟩⟩
  choose g hg heq using aux
  refine ⟨⟨g, hg, ?_⟩, heq⟩
  intro a b z hz
  have hd := (Motion.expand a b hz).1
  by_cases h : a = b
  · subst b
    filter_upwards [cover_self hx S a hd.1] with p hp
    exact congrArg (g a) hp.symm
  obtain ⟨ht, h'⟩ := (S.disk a).moves (S.disk b) hd
  have hc := ((S.patch a).cross_overlap (S.patch b) R₄ hx D₄ (atlas h₄)
    (atlas h₅) hd).1.continuousAt.tendsto
  rw [(S.patch a).cross_at (S.patch b) R₄ hx D₄ (atlas h₄) (atlas h₅)
    (ball_subset_closedBall hd.1) (ball_subset_closedBall ht) h'] at hc
  filter_upwards [heq a z (ball_subset_closedBall hd.1),
    hc.eventually (heq b _ (ball_subset_closedBall ht)), he a b h z hz] with p hu hv hp
  exact hu.trans (hp.trans hv.symm)

end

/- The actual logarithmic metric difference glues off the marked sections. -/
section
variable (m : SourceMetric hr)
local notation "m₄" => logMetric m (Patch.i (D)) ∘ (L)

def frameDiff (p : B) : ℝ := w₄ p - (m₄) p

local notation "F₀" a:max => frameDiff hx S a m

theorem frame_overlap (hz : z ∈ (T₄).coord.source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    F₀ k =ᶠ[𝓝 (x, z)] (F₀ l) ∘ (F₄) := by
  obtain ⟨hf, hv, _⟩ := fibre_sheet hx S k hz.1 ho
  have hg := fibre_sheet hx S l ((T₄).coord.map_source hz).1
    (fibre_on_overlap hx S k l hz ho)
  rw [← (T₄).fibre z hz] at hg
  have ht : AnalyticAt ℂ (F₄) (x, z) :=
    ((S.patch k).cross_overlap (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
      (System.Motion.expand k l hz).1).1
  obtain ⟨a, hi, hj, ha, he⟩ :=
    (D).branch_near R₄ hx D₄ (atlas h₄) (atlas h₅) (S.patch l) (arrows h₄)
      (Motion.expand k l hz).1
  obtain ⟨j, hu, hv'⟩ := ((approximation_agrees (markedMetric h₄) _ hv).and
    (approximation_agrees (markedMetric h₄) _ hg.2.1)).exists
  let d := approximation (markedMetric h₄) j
  filter_upwards [he, hf.continuousAt.eventually hu,
    (hg.1.comp ht).continuousAt.eventually hv',
    hf.continuousAt.eventually (a.branch.change.open_source.eventually_mem ha)]
    with p hp hp' hq hb
  let y := (L) p
  have hu' : a.branch.change y = (L₁) ((F₄) p) := hp
  have h (b : SourceMetric h₄) : b.normSq a.i y =
      Complex.normSq ((line (arrows h₄) 0).changeFrame a y) *
        b.normSq a.j (a.branch.change y) := b.compatible a _ hb
  change Real.log ((markedMetric h₄).normSq (D).i y) - Real.log (m.normSq (D).i y) =
    Real.log ((markedMetric h₄).normSq (S.patch l).i ((L₁) ((F₄) p))) -
    Real.log (m.normSq (S.patch l).i ((L₁) ((F₄) p)))
  change d.normSq (D).i y = _ at hp'
  change d.normSq (S.patch l).i ((L₁) ((F₄) p)) =
    (markedMetric h₄).normSq (S.patch l).i ((L₁) ((F₄) p)) at hq
  rw [← hp', ← hq, ← hi, ← hj, ← hu', h, h, Real.log_mul
    ((Complex.normSq_pos.mpr ((line (arrows h₄) 0).nonzero _ y hb)).ne')
    (d.positive _ _ (a.branch.target (a.branch.change.map_source hb))).ne',
    Real.log_mul ((Complex.normSq_pos.mpr ((line (arrows h₄) 0).nonzero _ y hb)).ne')
      (m.positive _ _ (a.branch.target (a.branch.change.map_source hb))).ne',
    add_sub_add_left_eq_sub]

end

/- A relative field for a clipped ratio, with all clipping confined to the marks. -/
section
variable (m : SourceMetric hr)
local notation "m₄" => logMetric m (Patch.i (D)) ∘ (L)
local notation "F₀" a:max => frameDiff hx S a m

def MarkClip (q : B → ℝ) : Prop :=
  (∀ z ∈ closedBall (0 : ℂ) (S.disk k).r, ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ q p) ∧
  (∀ t, (S.disk k).point 0 = (Y).prestable.marks t → q =ᶠ[𝓝 (x, 0)] 0) ∧
  (∀ l, k ≠ l → ∀ z ∈ ((S.disk k).small.change (S.disk l).small).source,
    q =ᶠ[𝓝 (x, z)] 1)

theorem frame_smooth (hz : z ∈ closedBall (0 : ℂ) (S.disk k).r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ (F₀ k) p := by
  have h₁ : (L) (x, z) ∈ valid h₅ (D).i := by
    let D' := S.patch k
    let T := Vertical.overPoint (forget h₄) D'.i D'.u (D'.lands z) (D'.projects z hz)
    have hT : T.point = D'.disk.point z := D'.position z hz
    have : IsIso T.contract := T.unchanged (fun t ht => ho t (hT.symm.trans ht))
    have hu : Smooth T.source.prestable.projection := by
      rw [← T.over_base]
      infer_instance
    rw [(D).sheet_at R₄ hx D₄ (atlas h₄) (atlas h₅) hz]
    change complexify d₅ ((complexify d₅).symm (D'.a z)) ∈
        (domains h₅ D'.i).coordinates.domain ∧
      Smooth ((domains h₅).curve D'.i
        (complexify d₅ ((complexify d₅).symm (D'.a z)))).prestable.projection
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨((select h₄).choose D'.i).inside (D'.lands z), hu⟩
  obtain ⟨hl, ha⟩ := (D).sheet_near R₄ hx D₄ (atlas h₄) (atlas h₅) hz
  filter_upwards [leaf_weight_smooth (markedMetric h₄) hx S k hl h₁, ha,
    hl.eventually_analyticAt] with p hp hq hr
  exact hp.sub ((log_smooth m hq.1).comp p (hr.contDiffAt.restrict_scalars ℝ))

end

/- Assemble the clipped ratio on all moving charts. -/
section
variable (m : SourceMetric hr)
local notation "m₄" => logMetric m (Patch.i (D)) ∘ (L)
local notation "F₀" a:max => frameDiff hx S a m

theorem clipped_field (q : Fin S.size → B → ℝ) (hq : ∀ a, MarkClip S a (q a)) :
    ∃ f : Relative.Field (χ₄), ∀ a z, z ∈ closedBall (0 : ℂ) (S.disk a).r →
      f.val a =ᶠ[𝓝 (x, z)] q a * F₀ a := by
  refine patch_field hx S (fun a => q a * F₀ a) ?_ ?_
  · intro a z hz
    by_cases h : ∃ t, (S.disk a).point z = (Y).prestable.marks t
    · obtain ⟨t, ht⟩ := h
      have he := (S.patch a).isolated z hz t ht
      subst z
      filter_upwards [((hq a).2.1 t ht).eventually_nhds] with p hp
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hp] with y hy
      exact (congrArg (· * (F₀ a) y) hy).trans (zero_mul _)
    filter_upwards [(hq a).1 z hz,
      frame_smooth hx S a m hz (fun t ht => h ⟨t, ht⟩)] with p hp hf
    exact hp.mul hf
  intro a b h z hz
  have ho (t) (ht : (S.disk a).point z = (Y).prestable.marks t) : False := by
    have hd := (Motion.expand a b hz).1
    have hz' := (S.patch a).isolated z (ball_subset_closedBall hd.1) t ht
    subst z
    exact (mark_alone S a t ht).self_of_nhds b h.symm hz
  let T := (χ₄).change a b
  have hu := (hq b).2.2 a h.symm (T.coord z) (T.coord.map_source hz)
  rw [← T.fibre z hz] at hu
  have hc := (T.smooth z hz).self_of_nhds.continuousAt
  filter_upwards [(hq a).2.2 b h z hz, hc.eventually hu,
    frame_overlap hx S a b m hz ho] with p ha hb he
  exact congrArg₂ (· * ·) (ha.trans hb.symm) he

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
