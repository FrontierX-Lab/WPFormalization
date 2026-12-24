import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSheetBranches
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskArrow

/-! All cuts with fixed compact support are represented by the same finite list of arrows. -/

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

theorem sheetSum_local (i : J₀) (K : Set V) (hc : IsCompact K)
    (hi : K ⊆ (Y₀).chart i) (j : J₀) (x : V) (hx : x ∈ (Y₀).chart j) :
    ∃ (J : Type) (_ : Fintype J) (e : J → Arrow S₀),
      (∀ k, (Y₀).source (e k) = j ∧ (Y₀).target (e k) = i ∧
        x ∈ (Y₀).overlap (e k) ∧ (Y₀).arrow (e k) x ∈ K) ∧
      ∀ᶠ y in 𝓝 x, (∀ k, y ∈ (Y₀).overlap (e k)) ∧
        ∀ v : V → ℝ, (∀ z, v z ≠ 0 → z ∈ K) →
          sheetSum hr i K v j y = ∑ k, v ((Y₀).arrow (e k) y) := by
  classical
  let T := (c₂) ⁻¹' K
  have ht : IsCompact T := (c₂).toHomeomorph.isCompact_preimage.mpr hc
  have hT := sheet_inside hr i K hi
  have hx' : c₁ x ∈ D₀ j := hx
  let J := Pieces.Fibre (S₀) j i (c₁ x) T
  let _ := fibre_finite (S₀) hx' ht hT
  let _ := Fintype.ofFinite J
  choose e hi' hj' h₁ h₂ using (fun a : J =>
    Forget.Fibre.realizes_branch (S₀) hx' hT a)
  refine ⟨J,by infer_instance,e,?_,?_⟩
  · intro a
    refine ⟨hi' a,hj' a,h₁ a,?_⟩
    change c₂ ((e a).branch.change (c₁ x)) ∈ K
    rw [(h₂ a).self_of_nhds,(germ hx' hT a).center]
    exact a.property.1
  have ho : ∀ᶠ y in 𝓝 x, ∀ a, y ∈ (Y₀).overlap (e a) :=
    eventually_all.mpr fun a => ((Y₀).overlapOpen _).eventually_mem (h₁ a)
  have he := (c₁).continuous.tendsto x
  filter_upwards [ho,he.eventually (eventually_all.mpr h₂),
    sheetSum_branches hr i K hc hi j x hx] with y hy hy' h
  refine ⟨hy,fun v hv => (h v hv).trans ?_⟩
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg (fun z => v (c₂ z)) (hy' a).symm

theorem sheetWeight_local (i : J₀) (v : V → ℝ) (hc : HasCompactSupport v)
    (hi : tsupport v ⊆ (Y₀).chart i) (j : J₀) (x : V) (hx : x ∈ (Y₀).chart j) :
    ∃ (J : Type) (_ : Fintype J) (e : J → Arrow S₀),
      (∀ k, (Y₀).source (e k) = j ∧ (Y₀).target (e k) = i ∧
        x ∈ (Y₀).overlap (e k) ∧ (Y₀).arrow (e k) x ∈ tsupport v) ∧
      ∀ᶠ y in 𝓝 x, (∀ k, y ∈ (Y₀).overlap (e k)) ∧
        sheetWeight hr i v j y = ∑ k, v ((Y₀).arrow (e k) y) := by
  obtain ⟨J,hJ,e,h,he⟩ := sheetSum_local hr i (tsupport v) hc hi j x hx
  exact ⟨J,hJ,e,h,he.mono fun _ hy => ⟨hy.1,hy.2 v (fun _ h => subset_tsupport v h)⟩⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
