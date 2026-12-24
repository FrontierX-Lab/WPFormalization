import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionPatch

/-! A closed regular disk with globally smooth parametrization on the actual atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection

open Metric

variable (hr : 2 < 2 * g + n) {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P)

theorem position_closed_disk (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C)
    {U : Scheme.{0}} [IsAffine U] (l : U ⟶ C.prestable.curve) [IsOpenImmersion l]
    (A : LocalChart (l ≫ C.prestable.projection) 1) {w : Model 1} (hw : w ∈ A.domain)
    (hy : A.point w ≫ l = (F.fixed i hz u).point) :
    ∃ (a : ℂ → Model e) (b : Model e → ℂ) (r : ℝ), 0 < r ∧
      ContDiff ℝ ∞ a ∧ a (w 0) = z ∧ AnalyticAt ℂ b z ∧ b z = w 0 ∧
      (∀ t, a t ∈ (Q i).coordinates.domain) ∧
      (∀ᶠ y in 𝓝 z, F.onChart i y = F.onChart i z → a (b y) = y) ∧
      ∀ t ∈ closedBall (w 0) r, AnalyticAt ℂ a t ∧ b (a t) = t ∧
        (fun _ => t) ∈ A.domain ∧ ∃ (ht : a t ∈ (Q i).coordinates.domain)
          (h : F.onChart i (a t) = F.onChart i z),
          F.atPoint i ht h u = A.point (fun _ => t) ≫ l := by
  obtain ⟨f,b,hf,hf₀,hb,hb₀,h₁,h₂,h₃⟩ := F.position_patch hr he hY hZ i hz u l A hw hy
  let c := w 0
  let f₀ := fun t => f (t + c)
  have ht : AnalyticAt ℂ f₀ 0 := by
    have h : AnalyticAt ℂ (fun t => t + c) 0 := analyticAt_id.add analyticAt_const
    refine AnalyticAt.comp ?_ h
    rw [zero_add]
    exact hf
  obtain ⟨p,hp,hp',hp''⟩ := Transverse.extend_disk ht
    ((Q i).coordinates.isOpen.mem_nhds (show f₀ 0 ∈ _ by
      rw [show f₀ 0 = f (0 + c) from rfl,zero_add,hf₀]
      exact hz))
  let a := fun t => p (t - c)
  have hae : a =ᶠ[𝓝 c] f := by
    have h : Tendsto (fun t => t - c) (𝓝 c) (𝓝 0) := by
      simpa using (tendsto_id (α := ℂ) (x := 𝓝 c)).sub_const c
    filter_upwards [h.eventually hp'] with t ht'
    exact ht'.trans (congrArg f (sub_add_cancel _ _))
  have ha : AnalyticAt ℂ a (w 0) := hf.congr hae.symm
  have hi : b ∘ a =ᶠ[𝓝 (w 0)] id := (hae.fun_comp b).trans h₁
  have hu : Tendsto b (𝓝 z) (𝓝 (w 0)) := hb₀ ▸ hb.continuousAt
  obtain ⟨r,hr',hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ha.eventually_analyticAt.and hi).and (hae.and h₃))
  refine ⟨a,b,r,hr',hp.comp (contDiff_id.sub contDiff_const),hae.eq_of_nhds.trans hf₀,
    hb,hb₀,fun t => hp'' _,?_,?_⟩
  · filter_upwards [hu.eventually hae,h₂] with y hy' hy''
    exact fun h => hy'.trans (hy'' h)
  intro t ht'
  obtain ⟨⟨ht₁,ht₂⟩,ht₃,ht₄⟩ := hs ht'
  refine ⟨ht₁,ht₂,?_⟩
  rw [ht₃]
  exact ht₄

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
