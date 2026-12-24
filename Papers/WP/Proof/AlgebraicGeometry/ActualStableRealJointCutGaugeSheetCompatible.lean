import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSheetForm

/-! Compatibility of traces of continuous forms under the original atlas arrows. -/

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

open Sheet ContinuousAlternatingMap

theorem sheetForm_compatible (i : J₀) (v : V → ℝ) (hc : HasCompactSupport v)
    (hi : tsupport v ⊆ (Y₀).chart i) {k : ℕ} (A : V → Alt d₀ k)
    (hA : ∀ z ∈ interior hr i, ContinuousAt A z)
    (hs : ∀ z ∈ interior hr i, z ∉ tsupport v → A z = 0) :
    CompatibleOn (Y₀) (interior hr) (sheetForm hr i v A) := by
  intro a x hx hy
  have hz := (interior_on_arrow hr a x hx).mp hy
  obtain ⟨J,hJ,e,_,hf⟩ := sheetForm_family hr i v hc hi _ _ hz
  let f := fun l => (Y₀).arrow (e l)
  let u := (Y₀).arrow a
  have h (y) (h : y ∈ (Y₀).overlap a) : ContDiffAt ℝ 1 u y :=
    (((Y₀).smooth a).contDiffAt (((Y₀).overlapOpen a).mem_nhds h)).of_le (by simp)
  have hf' : Represents hr i v ((Y₀).source a) x (fun l => f l ∘ u) := by
    filter_upwards [((Y₀).overlapOpen a).eventually_mem hx,
      (h x hx).continuousAt.eventually hf] with y hy' hv
    refine ⟨fun l => ⟨(hv.1 l).1.comp y (h y hy'),(hv.1 l).2⟩,?_⟩
    intro w hw
    exact (sheetSum_compatible hr i (tsupport v) hi w a y hy').trans (hv.2 w hw)
  rw [sheetForm_eq hr i v A hA hs _ x (fun l => f l ∘ u) hf',
    sheetForm_eq hr i v A hA hs _ _ f hf]
  apply ContinuousAlternatingMap.ext
  intro m
  rw [sumPull,sumPull,ContinuousAlternatingMap.sum_apply,
    compContinuousLinearMap_apply,ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hd : DifferentiableAt ℝ (f l) (u x) :=
    (hf.self_of_nhds.1 l).1.differentiableAt (by simp)
  rw [fderiv_comp x hd ((h x hx).differentiableAt (by simp))]
  rfl

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
