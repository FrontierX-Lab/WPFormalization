import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSheetLocal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSheetPositive

/-! Regularity of actual traces on the smooth part of each chart. -/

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

theorem sheetWeight_regular (i : J₀) (v : V → ℝ) (hc : HasCompactSupport v)
    (hi : tsupport v ⊆ (Y₀).chart i)
    (hv : ∀ x ∈ interior hr i, ContDiffAt ℝ 1 v x)
    (j : J₀) (x : V) (hx : x ∈ interior hr j) :
    ContDiffAt ℝ 1 (sheetWeight hr i v j) x := by
  obtain ⟨J,hJ,e,h,he⟩ := sheetWeight_local hr i v hc hi j x hx.1
  refine ContDiffAt.congr_of_eventuallyEq ?_ (he.mono fun _ hy => hy.2)
  refine ContDiffAt.sum fun k _ => ?_
  obtain ⟨hs,ht,ho,_⟩ := h k
  have hm := (interior_on_arrow hr (e k) x ho).mp (hs.symm ▸ hx)
  rw [ht] at hm
  exact (hv _ hm).comp x ((((Y₀).smooth (e k)).contDiffAt
    (((Y₀).overlapOpen _).mem_nhds ho)).of_le (by simp))

theorem sheetWeight_local_inside (i : J₀) (v : V → ℝ) (hc : HasCompactSupport v)
    (hi : tsupport v ⊆ (Y₀).chart i)
    (U : Set V) (hU : ∀ z ∈ tsupport v, U ∈ 𝓝 z)
    (j : J₀) (x : V) (hx : x ∈ interior hr j) :
    ∃ (J : Type) (_ : Fintype J) (e : J → Arrow S₀),
      (∀ k, (Y₀).source (e k) = j ∧ (Y₀).target (e k) = i ∧
        x ∈ (Y₀).overlap (e k) ∧ (Y₀).arrow (e k) x ∈ tsupport v) ∧
      ∀ᶠ y in 𝓝 x, (∀ k, y ∈ (Y₀).overlap (e k) ∧
          (Y₀).arrow (e k) y ∈ U ∩ interior hr i) ∧
        sheetWeight hr i v j y = ∑ k, v ((Y₀).arrow (e k) y) := by
  obtain ⟨J,hJ,e,h,he⟩ := sheetWeight_local hr i v hc hi j x hx.1
  refine ⟨J,hJ,e,h,?_⟩
  have hm : ∀ᶠ y in 𝓝 x, ∀ k, (Y₀).arrow (e k) y ∈ U ∩ interior hr i := by
    refine eventually_all.mpr fun k => ?_
    obtain ⟨hs,ht,ho,hs'⟩ := h k
    have hi' := (interior_on_arrow hr (e k) x ho).mp (hs.symm ▸ hx)
    rw [ht] at hi'
    exact ((Y₀).smooth (e k)).continuousOn.continuousAt
      (((Y₀).overlapOpen _).mem_nhds ho)
      (inter_mem (hU _ hs') ((interior_open hr i).mem_nhds hi'))
  exact (he.and hm).mono fun _ hy => ⟨fun k => ⟨hy.1.1 k,hy.2 k⟩,hy.1.2⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
