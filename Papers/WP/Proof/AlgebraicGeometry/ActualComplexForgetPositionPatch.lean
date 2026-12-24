import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionInverse

/-! Analytic parametrization by the actual position of the extra mark on the old curve. -/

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

open Fibre.Position

variable (hr : 2 < 2 * g + n) {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P)

theorem position_patch (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C)
    {U : Scheme.{0}} [IsAffine U] (l : U ⟶ C.prestable.curve) [IsOpenImmersion l]
    (A : LocalChart (l ≫ C.prestable.projection) 1) {w : Model 1} (hw : w ∈ A.domain)
    (hy : A.point w ≫ l = (F.fixed i hz u).point) :
    ∃ (a : ℂ → Model e) (d : Model e → ℂ), AnalyticAt ℂ a (w 0) ∧ a (w 0) = z ∧
      AnalyticAt ℂ d z ∧ d z = w 0 ∧ d ∘ a =ᶠ[𝓝 (w 0)] id ∧
      (∀ᶠ y in 𝓝 z, F.onChart i y = F.onChart i z → a (d y) = y) ∧
      ∀ᶠ t in 𝓝 (w 0), (fun _ => t) ∈ A.domain ∧
        ∃ (ht : a t ∈ (Q i).coordinates.domain) (h : F.onChart i (a t) = F.onChart i z),
          F.atPoint i ht h u = A.point (fun _ => t) ≫ l := by
  have hs : Smooth (P.curve (F.onIndex i) (F.onChart i z)).prestable.projection := by
    rw [← u.hom_over]
    infer_instance
  have hd := F.rank_smooth hr hY hZ i hz hs
  obtain ⟨f,r,hf,hf₀,hn,hc,hr',hr₀,h₁,h₂⟩ := disk he (F.analytic i z hz) hd
  obtain ⟨g,hg,hg₀,hg',h₃⟩ := F.position_disk hr he hY hZ i hz u f hf hf₀ hn hc l A hw hy
  obtain ⟨b,hb,hb₀,h₄,h₅⟩ := regular_inverse hg hg'
  rw [hg₀] at hb hb₀ h₄
  have ht : Tendsto b (𝓝 (w 0)) (𝓝 0) := hb₀ ▸ hb.continuousAt
  have hu : Tendsto r (𝓝 z) (𝓝 0) := hr₀ ▸ hr'.continuousAt
  refine ⟨f ∘ b,g ∘ r,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (show AnalyticAt ℂ f (b (w 0)) by rw [hb₀]; exact hf).comp hb
  · rw [Function.comp_apply,hb₀,hf₀]
  · exact (show AnalyticAt ℂ g (r z) by rw [hr₀]; exact hg).comp hr'
  · rw [Function.comp_apply,hr₀,hg₀]
  · filter_upwards [ht.eventually h₁,h₄] with t ht' ht''
    exact (congrArg g (show r (f (b t)) = b t from ht')).trans ht''
  · filter_upwards [hu.eventually h₅,h₂] with y hy' hy''
    exact fun h => (congrArg f (show b (g (r y)) = r y from hy')).trans (hy'' h)
  filter_upwards [ht.eventually h₃,h₄] with t ht' ht''
  rw [show g (b t) = t from ht''] at ht'
  exact ht'

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
