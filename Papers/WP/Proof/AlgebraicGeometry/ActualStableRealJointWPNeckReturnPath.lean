import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReturnRing

/-! Every return through a compact embedded plumbing ring gives an ordinary lifted loop. -/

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


open Drop.Thin

theorem annular_path {r : ℝ} {d : ℂ} (G : ℂ → FilledPoint Γ)
    (hg : ∀ z ∈ ringSet r d, ContinuousAt G z) (hi : InjOn G (ringSet r d))
    (ho : ∀ z ∈ ringSet r d, G z ∈ range (oldPoint Γ) → z ≠ 0)
    (x : ℍ) (δ : ℝ) (h : ∀ y ∈ ball x δ, oldPoint Γ (π₀ y) ∈ G '' ringSet r d)
    (a : Γ) (ha : a • x ∈ ball x δ) :
    ∃ (p : ℝ → ℍ) (f : ℝ → ℂ), Continuous p ∧ p 0 = x ∧ p 1 = a • p 0 ∧
      Continuous f ∧ f 1 = f 0 ∧ ∀ t, f t ∈ ringSet r d ∧ f t ≠ 0 ∧
        G (f t) = oldPoint Γ (π₀ (p t)) := by
  have hx := mem_ball_self (x := x) (pos_of_mem_ball ha)
  have hpc : IsPathConnected (ball x δ) := by
    have hne : ((fun z : ℍ => (z : ℂ)) '' ball x δ).Nonempty :=
      ⟨_,mem_image_of_mem _ ha⟩
    rw [UpperHalfPlane.image_coe_ball] at hne
    rw [UpperHalfPlane.isEmbedding_coe.isInducing.isPathConnected_iff,
      UpperHalfPlane.image_coe_ball]
    exact (convex_ball _ _).isPathConnected hne
  obtain ⟨c,hc⟩ := hpc.joinedIn x hx _ ha
  let p := c.extend
  have hp (t : ℝ) : p t ∈ ball x δ := by
    obtain ⟨k,hk⟩ := (show p t ∈ range c by rw [← c.extend_range]; exact mem_range_self _)
    exact hk ▸ hc k
  let D := ringSet r d
  let _ : Nonempty D := by
    obtain ⟨u,hu,_⟩ := h x hx
    exact ⟨⟨u,hu⟩⟩
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp (ringSet_compact r d)
  let g := D.domRestrict G
  have hg' : Continuous g := continuousOn_iff_continuous_domRestrict.mp
    (fun z hz => (hg z hz).continuousWithinAt)
  have hi' : Function.Injective g := fun z w e => Subtype.ext (hi z.2 w.2 e)
  let m (t : ℝ) := oldPoint Γ (π₀ (p t))
  let b := Function.invFun g ∘ m
  have hbm (t : ℝ) : g (b t) = m t := by
    obtain ⟨z,hz,hz'⟩ := h _ (hp t)
    exact Function.invFun_eq (f := g) (b := m t) ⟨⟨z,hz⟩,hz'⟩
  have hb : Continuous b := (hg'.isClosedEmbedding hi').isInducing.continuous_iff.mpr (by
    rw [show g ∘ b = m from funext hbm]
    exact (oldPoint_isOpenEmbedding Γ).continuous.comp
      ((OrbitSurface.continuous_projection Γ).comp p.continuous))
  have he : p 1 = a • p 0 := by rw [show p = c.extend from rfl,c.extend_one,c.extend_zero]
  refine ⟨p,fun t => (b t).val,p.continuous,c.extend_zero,he,
    continuous_subtype_val.comp hb,?_,fun t => ⟨(b t).2,ho _ (b t).2 ⟨_,(hbm t).symm⟩,hbm t⟩⟩
  apply congrArg Subtype.val
  apply hi'
  rw [hbm,hbm]
  unfold m
  rw [he,OrbitSurface.projection_smul]

theorem annular_returns {r : ℝ} {d : ℂ} (hr : 0 < r) (G : ℂ → FilledPoint Γ)
    (hg : ∀ z ∈ ringSet r d, ContinuousAt G z) (hi : InjOn G (ringSet r d))
    (ho : ∀ z ∈ ringSet r d, G z ∈ range (oldPoint Γ) ↔ z ≠ 0)
    (x : ℍ) (δ : ℝ) (h : ∀ y ∈ ball x δ, oldPoint Γ (π₀ y) ∈ G '' ringSet r d)
    (a b : Γ) (ha : a • x ∈ ball x δ) (hb : b • x ∈ ball x δ) :
    Commute a b := by
  obtain ⟨p,f,hp,hp₀,hp₁,hf,hf₁,hfp⟩ :=
    annular_path Γ G hg hi (fun z hz => (ho z hz).mp) x δ h a ha
  obtain ⟨q,g,hq,hq₀,hq₁,hg',hg₁,hgq⟩ :=
    annular_path Γ G hg hi (fun z hz => (ho z hz).mp) x δ h b hb
  refine commute_annular Γ a b p q hp hq (hp₀.trans hq₀.symm) hp₁ hq₁ hr G
    (fun z hz hn => ⟨hg z hz,(ho z hz).mpr hn⟩) f g hf hg' ?_ hf₁ hg₁ hfp hgq
  apply hi (hfp 0).1 (hgq 0).1
  rw [(hfp 0).2.2,(hgq 0).2.2,hp₀,hq₀]

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
