import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSparseGraph

/-! A uniform branch containing a full neighborhood in the relative smooth locus. -/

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

theorem ordinary_branch [IsAffine Z] [IsAffine S] (e : Z ⟶ S)
    (N : Z ⟶ line R) [Etale N]
    (v : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion v] (he : e = N ≫ foot R ≫ v)
    (m : Point Z) (U : Set (Point Z)) (hU : U ∈ around m) :
    ∃ V ∈ around m, ∀ᶠ s in around (m ≫ e), ∃ (d : ℝ) (a : ℂ → Point Z),
      0 < d ∧ (∀ w, a w ≫ e = s) ∧ Set.InjOn a (closedBall (0 : ℂ) d) ∧
      (∀ w ∈ closedBall (0 : ℂ) d, AnalyticPoints a w ∧ a w ∈ U) ∧
      ∀ u ∈ V, u ≫ e = s → u ∈ a '' closedBall (0 : ℂ) d := by
  classical
  let c := coordinate (m ≫ N)
  obtain ⟨B,hB,h₁,hb⟩ := affine_branch N m
  obtain ⟨D,hD,h₂,_⟩ := affine_branch v ((m ≫ N) ≫ foot R)
  have hw : ((m ≫ N) ≫ foot R) ≫ v = m ≫ e := by simp only [Category.assoc,he]
  rw [hw] at hD h₂
  have hd := (here h₂).2.1
  rw [hD] at hd
  have hc := (here h₁).2.1
  rw [hB] at hc
  let L := around (m ≫ e) ×ˢ 𝓝 (0 : ℂ)
  have hs : Tendsto Prod.fst L (around (m ≫ e)) := tendsto_fst
  have hz : Tendsto Prod.snd L (𝓝 (0 : ℂ)) := tendsto_snd
  have hl := graph_limit (tendsto_around.mp ((tendsto_around.mpr hd).comp hs))
    (hz.add (tendsto_const_nhds (x := coordinate (m ≫ N))))
  rw [zero_add,graph_center] at hl
  have hh := (tendsto_around.mpr hl).eventually (h₁.and ((tendsto_around.mpr hc).eventually hU))
  obtain ⟨A,hA,C,hC,h⟩ := eventually_prod_iff.mp hh
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hC
  have ht : Tendsto (fun u => coordinate (u ≫ N) - c) (around m) (𝓝 0) := by
    have h₀ := (value_tendsto ((point_self m).comp N) (MvPolynomial.X 0)).sub_const c
    rwa [show pull (m ≫ N) (MvPolynomial.X 0) - c = 0 from sub_self c] at h₀
  have hp := half_pos hr
  refine ⟨_,hb.and (ht.eventually (ball_mem_nhds _ hp)),?_⟩
  filter_upwards [hA,h₂] with s h₃ h₄
  let W := fun w => graph (D s) (w + c)
  have hw (w) (hw : w ∈ ball (0 : ℂ) r) :
      B (W w) ≫ N = W w ∧ AnalyticPoints (B ∘ W) w ∧ B (W w) ∈ U := by
    obtain ⟨⟨h₅,_,h₆⟩,h₇⟩ := h h₃ (hr' hw)
    exact ⟨h₅,h₆ W w rfl (graph_analytic _ _ _),h₇⟩
  let a := fun w => if w ∈ ball (0 : ℂ) r then B (W w) else B (W 0)
  have hr₂ : closedBall (0 : ℂ) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (half_lt_self hr)
  have ha (w) (hw : w ∈ ball (0 : ℂ) r) : a w = B (W w) := ite_eq_left hw
  refine ⟨r / 2,a,hp,?_,?_,?_,?_⟩
  · have eq (w) (h' : w ∈ ball (0 : ℂ) r) : B (W w) ≫ e = s := by
      rw [he,← Category.assoc,(hw w h').1,← Category.assoc,graph_foot,h₄.1]
    intro w
    unfold a
    split
    · exact eq w ‹_›
    exact eq 0 (mem_ball_self hr)
  · intro u hu v hv h'
    rw [ha _ (hr₂ hu),ha _ (hr₂ hv)] at h'
    have h'' := congrArg (fun w => coordinate (w ≫ N)) h'
    rw [(hw _ (hr₂ hu)).1,(hw _ (hr₂ hv)).1,graph_value,graph_value] at h''
    exact add_right_cancel h''
  · intro w hw'
    obtain ⟨_,hg,hu⟩ := hw _ (hr₂ hw')
    refine ⟨?_,(ha _ (hr₂ hw')).symm ▸ hu⟩
    filter_upwards [isOpen_ball.mem_nhds (hr₂ hw'),hg] with y hy hq q
    exact (hq q).congr (by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      rw [Function.comp_apply,ha _ hz])
  intro u hu hu'
  have h' : (u ≫ N) ≫ foot R = D s := by
    apply (cancel_mono v).mp
    rw [h₄.1,Category.assoc,Category.assoc,← he,hu']
  obtain ⟨h₀,h₁⟩ := hu
  refine ⟨coordinate (u ≫ N) - c,ball_subset_closedBall h₁,?_⟩
  rw [ha _ (hr₂ (ball_subset_closedBall h₁))]
  unfold W
  rw [sub_add_cancel,← h',graph_center,h₀]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
