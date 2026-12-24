import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSheetPull
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSheetGerms

/-! Continuity extends pullback equality across coincident sheets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter CategoryTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => RealModel d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "W" => Model d₀
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
open Physical Physical.SmoothCurves Physical.Boundary Weak

namespace Sheet

open ContinuousAlternatingMap
variable {d k : ℕ} {I J : Type} [Fintype I] [Fintype J]
local notation "E" => RealModel d

theorem sumPull_eq {f : I → E → E} {g : J → E → E} {A : E → Alt d k}
    {x : E} {K U : Set E}
    (hf : ∀ᶠ y in 𝓝 x, ∀ i, ContDiffAt ℝ 1 (f i) y ∧ f i y ∈ U)
    (hg : ∀ᶠ y in 𝓝 x, ∀ i, ContDiffAt ℝ 1 (g i) y ∧ g i y ∈ U)
    (hA : ∀ z ∈ U, ContinuousAt A z) (hs : ∀ z ∈ U, z ∉ K → A z = 0)
    (ht : ∀ᶠ y in 𝓝 x, ∀ v : E → ℝ, (∀ z, v z ≠ 0 → z ∈ K) →
      ∑ i, v (f i y) = ∑ j, v (g j y)) :
    sumPull f A x = sumPull g A x := by
  have hm : ∀ᶠ y in 𝓝 x, ∀ i, ContinuousAt (Sum.elim f g i) y ∧ Sum.elim f g i y ∈ U := by
    filter_upwards [hf,hg] with y h h' i
    cases i with
    | inl a => exact ⟨(h a).1.continuousAt,(h a).2⟩
    | inr a => exact ⟨(h' a).1.continuousAt,(h' a).2⟩
  have hcf : ContinuousAt (sumPull f A) x :=
    sumPull_continuous (fun i => (hf.self_of_nhds i).1)
      (fun i => hA _ (hf.self_of_nhds i).2)
  have hcg : ContinuousAt (sumPull g A) x :=
    sumPull_continuous (fun i => (hg.self_of_nhds i).1)
      (fun i => hA _ (hg.self_of_nhds i).2)
  by_contra hn
  have he := (hcf.sub hcg).eventually_ne (sub_ne_zero.mpr hn)
  have hh := same_germ (Sum.elim f g) (hm.mono fun _ hy i => (hy i).1)
  obtain ⟨y,hy,hy',hc,ht'⟩ := (hh.and_eventually (he.and (hm.and ht))).exists
  exact hy' (sub_eq_zero.mpr (sumPull_point hy (fun i => hs _ (hc i).2) ht'))

end Sheet

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
