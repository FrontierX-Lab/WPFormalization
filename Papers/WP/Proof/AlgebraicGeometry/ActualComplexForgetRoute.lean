import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetJoined
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProductLift

/-! A lift to the threefold comparison, analytic near each point of a source overlap. -/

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

variable {A B D E : Family g n} {V W X : Scheme.{0}}
    (C : MarkedChartSpan A.ground B.ground A.family B.family W)
    (L : MarkedChartSpan A.ground D.ground A.family D.family V)
    (R : MarkedChartSpan B.ground E.ground B.family E.family X)
    (a : Model e → Point W) (b : Model e → Point V) (c : Model e → Point X) (x : Model e)

structure Route where
  T : Scheme.{0}
  u : T ⟶ W
  v : T ⟶ V
  w : T ⟶ X
  chart : Joined C L R u v w
  path : Model e → Point T
  regular : AnalyticPoints path x
  first : ∀ᶠ z in 𝓝 x, path z ≫ u = a z
  second : ∀ᶠ z in 𝓝 x, path z ≫ v = b z
  third : ∀ᶠ z in 𝓝 x, path z ≫ w = c z

set_option maxHeartbeats 1200000 in
-- Only the original left-hand étale comparisons are needed for the analytic lift.
theorem route [IsAffine A.base] [IsAffine B.base] [IsAffine V] [IsAffine W] [IsAffine X]
    [Etale L.left] [Etale R.left]
    (ha : AnalyticPoints a x) (hb : AnalyticPoints b x) (hc : AnalyticPoints c x)
    (hl : ∀ᶠ z in 𝓝 x, a z ≫ C.left = b z ≫ L.left)
    (hr : ∀ᶠ z in 𝓝 x, a z ≫ C.right = c z ≫ R.left) :
    Nonempty (Route C L R a b c x) := by
  obtain ⟨α,hα,eα⟩ := lift_product _ _ ha hb hl
  let i := pullback.fst C.left L.left
  let j := pullback.snd C.left L.left
  have hm : ∀ᶠ z in 𝓝 x, α z ≫ i ≫ C.right = c z ≫ R.left := by
    filter_upwards [eα,hr] with z hz hz'
    rw [← Category.assoc, hz.1,hz']
  obtain ⟨β,hβ,eβ⟩ := lift_product _ _ hα hc hm
  let l := pullback.fst (i ≫ C.right) R.left
  let r := pullback.snd (i ≫ C.right) R.left
  have hl' : (l ≫ i) ≫ C.left = (l ≫ j) ≫ L.left := by
    rw [Category.assoc,pullback.condition,Category.assoc]
  have hr' : (l ≫ i) ≫ C.right = r ≫ R.left := by
    rw [Category.assoc,pullback.condition]
  obtain ⟨F⟩ := join C L R _ _ _ hl' hr'
  refine ⟨⟨_, l ≫ i, l ≫ j, r, F, β, hβ, ?_,?_, eβ.mono fun _ h => h.2⟩⟩
  · filter_upwards [eα,eβ] with z hz hz'
    rw [← Category.assoc,hz'.1,hz.1]
  filter_upwards [eα,eβ] with z hz hz'
  rw [← Category.assoc,hz'.1,hz.2]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
