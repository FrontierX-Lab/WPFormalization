import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRadial
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSparseDisk

/-! A hyperbolic loop cannot fit in an embedded disk with at most one marked point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicThin
open WP.V5.Local.ConformalWitness.FiniteCuspCap
local notation "SL₂" => SL(2, ℝ)

theorem no_hyperbolic_disk (c : Γ) (hc : 2 < |Matrix.trace c.val.val|)
    {d : ℝ} (hd : 0 < d) (F : ℂ → FilledPoint Γ)
    (hf : ∀ z ∈ closedBall (0 : ℂ) d, ContinuousAt F z)
    (hi : InjOn F (closedBall (0 : ℂ) d))
    (hs : ∀ a ∈ closedBall (0 : ℂ) d, ∀ b ∈ closedBall (0 : ℂ) d,
      F a ∉ range (oldPoint Γ) → F b ∉ range (oldPoint Γ) → F a = F b)
    {x : ℍ} {r : ℝ} (hy : (c : SL₂) • x ∈ ball x r)
    (ha : ∀ z ∈ ball x r, oldPoint Γ (π₀ z) ∈ F '' closedBall (0 : ℂ) d) : False := by
  classical
  by_cases ho : ∀ z ∈ closedBall (0 : ℂ) d, F z ∈ range (oldPoint Γ)
  · have he := sparse_disk Γ hd F hf hi ho hy (OrbitSurface.projection_smul Γ c x).symm ha
    have he' : c = 1 := IsCancelSMul.right_cancel c 1 x (he.symm.trans (one_smul _ _).symm)
    rw [he'] at hc
    norm_num [Matrix.trace,Fin.sum_univ_two] at hc
  push Not at ho
  obtain ⟨a,ha',ho⟩ := ho
  obtain ⟨q,hq⟩ : ∃ q, F a = newPoint Γ q := by
    cases h : F a with
    | inl y => exact False.elim (ho ⟨y,h.symm⟩)
    | inr q => exact ⟨q,rfl⟩
  obtain ⟨U,hU,hu⟩ := cusp_exclusion Γ c hc q
  obtain ⟨H,hH,h₀,hD,hN,h₁⟩ :=
    shrink_puncture ha' ((hf a ha').preimage_mem_nhds (hq.symm ▸ hU))
  let D := closedBall (0 : ℂ) d
  let _ : Nonempty D := ⟨⟨a,ha'⟩⟩
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let g := D.domRestrict F
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp
    (fun z hz => (hf z hz).continuousWithinAt)
  have hg' : Function.Injective g := fun z w he => Subtype.ext (hi z.2 w.2 he)
  have hpc : IsPathConnected (ball x r) := by
    have hne : ((fun z : ℍ => (z : ℂ)) '' ball x r).Nonempty :=
      ⟨_,mem_image_of_mem _ hy⟩
    rw [UpperHalfPlane.image_coe_ball] at hne
    rw [UpperHalfPlane.isEmbedding_coe.isInducing.isPathConnected_iff,
      UpperHalfPlane.image_coe_ball]
    exact (convex_ball _ _).isPathConnected hne
  obtain ⟨p,hp⟩ := hpc.joinedIn x (mem_ball_self (pos_of_mem_ball hy)) _ hy
  let l := p.extend
  have hl (t : ℝ) : l t ∈ ball x r := by
    obtain ⟨k,hk⟩ := (show l t ∈ range p by rw [← p.extend_range]; exact mem_range_self _)
    exact hk ▸ hp k
  let m (t : ℝ) := oldPoint Γ (π₀ (l t))
  let b := Function.invFun g ∘ m
  have hbm (t : ℝ) : g (b t) = m t := by
    obtain ⟨z,hz,hz'⟩ := ha _ (hl t)
    exact Function.invFun_eq (f := g) (b := m t) ⟨⟨z,hz⟩,hz'⟩
  have hb : Continuous b := (hg.isClosedEmbedding hg').isInducing.continuous_iff.mpr (by
    rw [show g ∘ b = m from funext hbm]
    exact (oldPoint_isOpenEmbedding Γ).continuous.comp
      ((OrbitSurface.continuous_projection Γ).comp l.continuous))
  have hb' (t : ℝ) : (b t).val ≠ a := by
    intro h
    have he : F (b t).val = m t := hbm t
    rw [h] at he
    exact ho ⟨_,he.symm⟩
  have he : l 1 = c.val • l 0 := by rw [show l = p.extend from rfl,p.extend_one,p.extend_zero]
  have hx : b 0 = b 1 := by
    apply hg'
    rw [hbm,hbm]
    unfold m
    rw [he]
    exact congrArg _ (OrbitSurface.projection_smul Γ c _).symm
  let k (t : unitInterval × ℝ) := H (t.1, (b t.2).val)
  have hk : Continuous k := hH.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp (hb.comp continuous_snd)))
  have hW (t : unitInterval × ℝ) := hD t.1 _ (b t.2).property
  have hK (t : unitInterval × ℝ) : F (k t) ∈ range (oldPoint Γ) := by
    by_contra hn
    exact hN t.1 _ (hb' t.2) (hi (hW t) ha' (hs _ (hW t) _ ha' hn ho))
  obtain ⟨u,huc,hue,huf⟩ := moving_lift Γ c l l.continuous he (F ∘ k)
    (continuous_iff_continuousAt.mpr fun t => (hf (k t) (hW t)).comp hk.continuousAt)
    hK (fun t => by change F (H (0, (b t).val)) = _; rw [h₀]; exact hbm t)
    (fun t => by simp only [Function.comp_apply,k,hx])
  apply hu u huc hue
  intro t
  rw [huf]
  exact h₁ _ (b t).property


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
