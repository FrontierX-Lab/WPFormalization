import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSheetRegular

/-! Coincidences in a finite family are germwise on a dense set of the chart. -/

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

open Set

theorem dense_regular {E : Type} [TopologicalSpace E] (A : Set E) :
    Dense (_root_.interior (closure A) ∪ (closure A)ᶜ) := by
  rw [dense_iff_inter_open]
  intro U ho hu
  by_cases h : U ⊆ closure A
  · obtain ⟨x,hx⟩ := hu
    exact ⟨x,hx,Or.inl (interior_maximal h ho hx)⟩
  obtain ⟨x,hx,hn⟩ := not_subset.mp h
  exact ⟨x,hx,Or.inr hn⟩

theorem same_germ {E : Type} [NormedAddCommGroup E] [BaireSpace E]
    {J : Type} [Finite J] (f : J → E → E) {x : E}
    (h : ∀ᶠ y in 𝓝 x, ∀ k, ContinuousAt (f k) y) :
    ∃ᶠ y in 𝓝 x, ∀ i j, f i y = f j y → f i =ᶠ[𝓝 y] f j := by
  let A := fun i j => {y | f i y = f j y}
  let D := fun i j => _root_.interior (closure (A i j)) ∪ (closure (A i j))ᶜ
  have ho (i j) : IsOpen (D i j) := isOpen_interior.union isClosed_closure.isOpen_compl
  have hd : Dense (⋂ i, ⋂ j, D i j) := dense_iInter_of_isOpen
    (fun i => isOpen_iInter_of_finite (ho i))
    (fun i => dense_iInter_of_isOpen (ho i) (fun j => dense_regular _))
  have hf := mem_closure_iff_frequently.mp (hd x)
  refine (hf.and_eventually (eventually_eventually_nhds.mpr h)).mono ?_
  intro y hy i j he
  have ha : y ∈ closure (A i j) := subset_closure he
  have hb := (mem_iInter.mp (mem_iInter.mp hy.1 i) j).resolve_right (not_not.mpr ha)
  filter_upwards [mem_interior_iff_mem_nhds.mp hb,hy.2] with z hz hc
  by_contra hn
  have he' := ((hc i).sub (hc j)).eventually_ne (sub_ne_zero.mpr hn)
  obtain ⟨w,hw,hw'⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually he').exists
  exact hw' (sub_eq_zero.mpr hw)

end Sheet

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
