import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSheetForm

/-! A single local expansion for the weight and all its supported forms. -/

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

open Sheet

theorem sheetForm_local (i : J₀) (v : V → ℝ) (hc : HasCompactSupport v)
    (hi : tsupport v ⊆ (Y₀).chart i) (j : J₀) (x : V) (hx : x ∈ interior hr j) :
    ∃ (J : Type) (_ : Fintype J) (e : J → Arrow S₀),
      (∀ l, (Y₀).source (e l) = j ∧ (Y₀).target (e l) = i ∧
        x ∈ (Y₀).overlap (e l) ∧ (Y₀).arrow (e l) x ∈ tsupport v) ∧
      ∀ᶠ y in 𝓝 x, (∀ l, y ∈ (Y₀).overlap (e l) ∧
          (Y₀).arrow (e l) y ∈ interior hr i) ∧
        sheetWeight hr i v j y = ∑ l, v ((Y₀).arrow (e l) y) ∧
        ∀ (k : ℕ) (A : V → Alt d₀ k), (∀ z ∈ interior hr i, ContinuousAt A z) →
          (∀ z ∈ interior hr i, z ∉ tsupport v → A z = 0) →
          sheetForm hr i v A j y = ∑ l, (A ((Y₀).arrow (e l) y)).compContinuousLinearMap
            (fderiv ℝ ((Y₀).arrow (e l)) y) := by
  obtain ⟨J,hJ,e,h,he⟩ := sheetForm_family hr i v hc hi j x hx
  refine ⟨J,hJ,e,h,?_⟩
  have ho : ∀ᶠ y in 𝓝 x, ∀ l, y ∈ (Y₀).overlap (e l) :=
    eventually_all.mpr fun l => ((Y₀).overlapOpen _).eventually_mem (h l).2.2.1
  filter_upwards [ho,eventually_eventually_nhds.mpr he] with y hy hy'
  have h₀ := hy'.self_of_nhds
  exact ⟨fun l => ⟨hy l,(h₀.1 l).2⟩,h₀.2 v (fun _ hu => subset_tsupport v hu),
    fun _ A hA hs => sheetForm_eq hr i v A hA hs j y (fun l => (Y₀).arrow (e l)) hy'⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
