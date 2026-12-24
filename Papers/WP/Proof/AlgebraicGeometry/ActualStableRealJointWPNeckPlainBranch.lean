import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlainLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSparseBranch

/-! Continue a specified analytic plot within a genuine relative curve chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

open Smoothing Forget.Fibre.Jet Polynomial PencilSlice


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

local notation "o" => IsLocalRing.closedPoint ℂ

variable {S Z W : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

open Metric
variable {R : Type} [CommRing R]
open WP.Geometry WP.AlgebraicGeometry.CurveGenus

theorem graph_plot {a : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ a z)
    (s : Point (Spec (CommRingCat.of R))) :
    AnalyticPoints (fun t => graph s (a t)) z := by
  filter_upwards [ha.eventually_analyticAt] with t ht b
  have h := (graph_analytic s 0 (a t)).self_of_nhds b
  simp only [add_zero] at h
  exact h.comp ht

theorem continue_branch [IsAffine Z] [IsAffine S] (e : Z ⟶ S)
    (N : Z ⟶ line R) [Etale N]
    (v : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion v] (he : e = N ≫ foot R ≫ v)
    (m : Point Z) (U : Set (Point Z)) (hU : U ∈ around m)
    {I : Type} {L : Filter I} {s : I → Point S} (hs : PointLimit s L (m ≫ e))
    {a : ℂ → Point Z} {c : ℂ} (ha : AnalyticPoints a c) (h₀ : a c = m)
    (hv : ∀ᶠ t in 𝓝 c, a t ≫ e = m ≫ e) :
    ∃ d : ℝ, 0 < d ∧ ∃ b : I → ℂ → Point Z,
      (∀ᶠ j in L, (∀ t, b j t ≫ e = s j) ∧
        ∀ t ∈ ball c d, AnalyticPoints (b j) t ∧ b j t ∈ U) ∧
      ∀ t ∈ ball c d, PointLimit (fun j => b j t) L (a t) := by
  classical
  obtain ⟨B,hB,h₁,hb⟩ := affine_branch N m
  obtain ⟨D,hD,h₂,_⟩ := affine_branch v ((m ≫ N) ≫ foot R)
  have hw : ((m ≫ N) ≫ foot R) ≫ v = m ≫ e := by simp only [Category.assoc,he]
  rw [hw] at hD h₂
  have hd := (here h₂).2.1
  rw [hD] at hd
  have hc := (here h₁).2.1
  rw [hB] at hc
  let f (z : ℂ) := coordinate (a z ≫ N)
  have hf : AnalyticAt ℂ f c := value_analytic (ha.comp N) _
  let W (j : I) (t : ℂ) := graph (D (s j)) (f t)
  have hd' := (tendsto_around.mpr hd).comp (tendsto_around.mpr hs)
  have hl : PointLimit (fun j : I × ℂ => W j.1 j.2) (L ×ˢ 𝓝 c) (m ≫ N) := by
    have ht := graph_limit (tendsto_around.mp (hd'.comp
      (tendsto_fst (g := 𝓝 c)))) (hf.continuousAt.tendsto.comp tendsto_snd)
    rwa [show f c = coordinate (m ≫ N) by rw [← h₀],graph_center] at ht
  have hh := (tendsto_around.mpr hl).eventually (h₁.and ((tendsto_around.mpr hc).eventually hU))
  obtain ⟨A,hA,C,hC,h⟩ := eventually_prod_iff.mp hh
  have ht : PointLimit a (𝓝 c) m := h₀ ▸ fun q => (ha.self_of_nhds q).continuousAt.tendsto
  have hC₁ : ∀ᶠ t in 𝓝 c, C t := hC
  have hB' := (tendsto_around.mpr ht).eventually
    ((tendsto_around.mpr ((point_self m).comp N)).eventually h₁)
  have hC' := (hC₁.and hv).and (((tendsto_around.mpr ht).eventually hb).and
    (hf.eventually_analyticAt.and hB'))
  obtain ⟨d,hd₀,hb'⟩ := Metric.mem_nhds_iff.mp hC'
  let b (j : I) (t : ℂ) := if t ∈ ball c d then B (W j t) else B (W j c)
  have he' (j : I) {t : ℂ} (ht : t ∈ ball c d) : b j t = B (W j t) := ite_eq_left ht
  refine ⟨d,hd₀,b,?_,?_⟩
  · filter_upwards [hA,(tendsto_around.mpr hs).eventually h₂] with j hj hj'
    have hw (t) (ht : t ∈ ball c d) : B (W j t) ≫ e = s j := by
      rw [he,← Category.assoc,(h hj (hb' ht).1.1).1.1,← Category.assoc]
      exact (congrArg (fun q => q ≫ v) (graph_foot (D (s j)) (f t))).trans hj'.1
    constructor
    · intro t
      unfold b
      split
      · exact hw t ‹_›
      exact hw c (mem_ball_self hd₀)
    intro t ht
    obtain ⟨⟨_,_,ha'⟩,hu⟩ := h hj (hb' ht).1.1
    refine ⟨?_,(he' j ht).symm ▸ hu⟩
    have hu' := ha' (W j) t rfl (graph_plot (hb' ht).2.2.1 _)
    filter_upwards [isOpen_ball.mem_nhds ht,hu'] with y hy hq q
    exact (hq q).congr (by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      rw [Function.comp_apply,he' _ hz])
  intro t ht
  obtain ⟨⟨_,hv'⟩,ht'',_,hq⟩ := hb' ht
  have h' : (a t ≫ N) ≫ foot R = (m ≫ N) ≫ foot R := by
    apply (cancel_mono v).mp
    simp only [Category.assoc,← he,hv']
  have hm : PointLimit (fun j => W j t) L (a t ≫ N) := by
    have hw' := graph_limit (tendsto_around.mp hd') (tendsto_const_nhds (x := f t))
    rwa [← h',show f t = coordinate (a t ≫ N) from rfl,graph_center] at hw'
  have hq'' : PointLimit B (around (a t ≫ N)) (B (a t ≫ N)) := hq.2.1
  rw [ht''] at hq''
  exact fun q => (((tendsto_around.mp ((tendsto_around.mpr hq'').comp
    (tendsto_around.mpr hm))) q).congr' (Eventually.of_forall fun j => by
      simp only [Function.comp_apply,he' _ ht]))

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
