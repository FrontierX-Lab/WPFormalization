import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSparseNeighborhood
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyChart

/-! Uniform analytic disks with moving centres through pairs of nearby fibre points. -/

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


theorem through_pair [IsAffine Z] [IsAffine S] (e : Z ⟶ S)
    (N : Z ⟶ line R) [Etale N]
    (v : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion v] (he : e = N ≫ foot R ≫ v)
    (m : Point Z) (U : Set (Point Z)) (hU : U ∈ around m) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ z in around m ×ˢ around m, z.1 ≫ e = z.2 ≫ e →
      ∃ b : ℂ → Point Z, (∀ w, b w ≫ e = z.1 ≫ e) ∧ Set.InjOn b (ball 0 r) ∧
        b 0 = z.1 ∧ b (coordinate (z.2 ≫ N) - coordinate (z.1 ≫ N)) = z.2 ∧
        ∀ w ∈ ball 0 r, AnalyticPoints b w ∧ b w ∈ U := by
  classical
  obtain ⟨B,hB,h₁,hb⟩ := affine_branch N m
  let L := around m ×ˢ 𝓝 (0 : ℂ)
  have hL : Tendsto Prod.fst L (around m) := tendsto_fst
  have hz : Tendsto Prod.snd L (𝓝 (0 : ℂ)) := tendsto_snd
  have hf := (tendsto_around.mp hL).comp N
  have hc := value_tendsto hf (MvPolynomial.X 0)
  have hl := graph_limit (hf.comp (foot R)) (hz.add hc)
  rw [zero_add,show pull (m ≫ N) (MvPolynomial.X 0) = coordinate (m ≫ N) from rfl,
    graph_center] at hl
  have h₂ := (here h₁).2.1
  rw [hB] at h₂
  obtain ⟨V,hV,W,hW,h⟩ := eventually_prod_iff.mp
    ((tendsto_around.mpr hl).eventually (h₁.and ((tendsto_around.mpr h₂).eventually hU)))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hW
  have hc' : Tendsto (fun x : Point Z => coordinate (x ≫ N)) (around m)
      (𝓝 (coordinate (m ≫ N))) := value_tendsto ((point_self m).comp N) _
  have hu := (hc'.comp (tendsto_snd (f := around m))).sub
    (hc'.comp (tendsto_fst (g := around m)))
  rw [sub_self] at hu
  refine ⟨r,hr,?_⟩
  filter_upwards [tendsto_fst.eventually hV,tendsto_fst.eventually hb,tendsto_snd.eventually hb,
    hu.eventually (ball_mem_nhds _ hr)] with z hV₁ hf₁ hf₂ hsub heq
  let T := (z.1 ≫ N) ≫ foot R
  let c := coordinate (z.1 ≫ N)
  let G := fun w => graph T (w + c)
  have hg (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) :
      B (G w) ≫ N = G w ∧ AnalyticPoints (B ∘ G) w ∧ B (G w) ∈ U := by
    obtain ⟨⟨h₃,-,h₄⟩,h₅⟩ := h hV₁ (hr' hw)
    exact ⟨h₃,h₄ G w rfl (graph_analytic _ _ _),h₅⟩
  let b := fun w => if w ∈ ball (0 : ℂ) r then B (G w) else z.1
  have ha (w) (hw : w ∈ ball (0 : ℂ) r) : b w = B (G w) := ite_eq_left hw
  refine ⟨b,?_,?_,?_,?_,?_⟩
  · intro w
    by_cases hw : w ∈ ball (0 : ℂ) r
    · rw [ha w hw,he,← Category.assoc,(hg w hw).1,← Category.assoc,graph_foot]
      simp only [T,Category.assoc]
    exact congrArg (· ≫ e) (ite_eq_right hw)
  · intro u hu v hv h'
    rw [ha _ hu,ha _ hv] at h'
    have h'' := congrArg (fun w => coordinate (w ≫ N)) h'
    rw [(hg _ hu).1,(hg _ hv).1,graph_value,graph_value] at h''
    exact add_right_cancel h''
  · rw [ha 0 (mem_ball_self hr)]
    simp only [G,c,T,zero_add,graph_center,hf₁]
  · have ht : T = (z.2 ≫ N) ≫ foot R := by
      apply (cancel_mono v).mp
      unfold T
      simp only [Category.assoc,← he,heq]
    dsimp only [Function.comp_apply] at hsub
    rw [ha _ hsub]
    unfold G c
    rw [sub_add_cancel,ht,graph_center,hf₂]
  intro w hw
  obtain ⟨-,hga,hgu⟩ := hg w hw
  refine ⟨?_,(ha w hw).symm ▸ hgu⟩
  filter_upwards [isOpen_ball.mem_nhds hw,hga] with y hy hq q
  exact (hq q).congr (by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    rw [Function.comp_apply,ha _ hz])

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
