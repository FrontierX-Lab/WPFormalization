import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProjection

/-! Uniqueness of analytic germs over an étale map and lifting to a fibre product. -/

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

variable {S T V : Scheme.{0}} {x : Model e}

theorem precompose {a : Model d → Point T} {f : Model e → Model d}
    (ha : AnalyticPoints a (f x)) (hf : AnalyticAt ℂ f x) :
    AnalyticPoints (a ∘ f) x := by
  unfold AnalyticPoints RegularNear at *
  filter_upwards [hf.continuousAt.eventually ha,hf.eventually_analyticAt] with y hy hy'
  intro r
  exact (hy r).comp hy'

theorem unique_germ [IsAffine S] [IsAffine T] (f : T ⟶ S) [Etale f]
    {a b : Model e → Point T} (ha : AnalyticPoints a x) (hb : AnalyticPoints b x)
    (he : a x = b x) (hp : ∀ᶠ z in 𝓝 x, a z ≫ f = b z ≫ f) :
    ∀ᶠ z in 𝓝 x, a z = b z := by
  obtain ⟨l,h⟩ := affine_lift f (hb.comp f) (show b x ≫ f = b x ≫ f by rfl)
  have h₁ : ∀ᶠ z in 𝓝 x, a z = l z := by
    apply h.unique (p := id) (c := a) tendsto_id _ hp
    intro r
    rw [← he]
    exact ((show RegularNear _ x from ha).self_of_nhds r).continuousAt
  have h₂ : ∀ᶠ z in 𝓝 x, b z = l z := by
    apply h.unique (p := id) (c := b) tendsto_id _ (Eventually.of_forall fun _ => rfl)
    intro r
    exact ((show RegularNear _ x from hb).self_of_nhds r).continuousAt
  filter_upwards [h₁,h₂] with z hz hz'
  exact hz.trans hz'.symm

theorem lift_product [IsAffine S] [IsAffine T] [IsAffine V] (f : V ⟶ S) (g : T ⟶ S)
    [Etale g] {a : Model e → Point V} {b : Model e → Point T}
    (ha : AnalyticPoints a x) (hb : AnalyticPoints b x)
    (hp : ∀ᶠ z in 𝓝 x, a z ≫ f = b z ≫ g) :
    ∃ c : Model e → Point (pullback f g), AnalyticPoints c x ∧
      ∀ᶠ z in 𝓝 x, c z ≫ pullback.fst f g = a z ∧ c z ≫ pullback.snd f g = b z := by
  let w := pullback.lift (a x) (b x) hp.self_of_nhds
  obtain ⟨c,h⟩ := affine_lift (pullback.fst f g) ha
    (show w ≫ pullback.fst f g = a x from pullback.lift_fst _ _ _)
  refine ⟨c,h.analytic,h.projects.and (unique_germ g (h.analytic.comp _) hb ?_ ?_)⟩
  · rw [h.at_center,pullback.lift_snd]
  filter_upwards [h.projects,hp] with z hz hz'
  rw [Category.assoc,← pullback.condition,← Category.assoc,hz,hz']

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
