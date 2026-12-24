import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSheetSum

/-! The identity isomorphism gives a lower bound without reducing the multiplicity. -/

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

theorem sheetWeight_nonneg (i : J₀) (v : V → ℝ) (hv : ∀ z, 0 ≤ v z)
    (j : J₀) (x : V) : 0 ≤ sheetWeight hr i v j x :=
  finsum_nonneg (fun _ => hv _)

theorem sheetWeight_ge (i : J₀) (v : V → ℝ) (hc : HasCompactSupport v)
    (hi : tsupport v ⊆ (Y₀).chart i) (hv : ∀ z, 0 ≤ v z) (x : V) :
    v x ≤ sheetWeight hr i v i x := by
  classical
  by_cases hx : x ∈ tsupport v
  · let T := (c₂) ⁻¹' tsupport v
    have ht : IsCompact T := (c₂).toHomeomorph.isCompact_preimage.mpr hc
    have hT := sheet_inside hr i (tsupport v) hi
    have hx' : c₁ x ∈ D₀ i := hi hx
    have hh : c₁ x ∈ T := by
      change c₂ (c₁ x) ∈ tsupport v
      rwa [ContinuousLinearEquiv.symm_apply_apply]
    let a : (Q).Sheets i i (c₁ x) T := ⟨⟨c₁ x,hh⟩,𝟙 _⟩
    have : Finite ((Q).Sheets i i (c₁ x) T) := by
      let _ := fibre_finite (S₀) hx' ht hT
      exact Finite.of_equiv _ (sheetEquiv (S₀) hx' hT).symm
    let _ := Fintype.ofFinite ((Q).Sheets i i (c₁ x) T)
    rw [sheetWeight,sheetSum_eq hr i _ hi v i (hi hx),finsum_eq_sum_of_fintype]
    have he : v x = v (c₂ a.1.val) := by simp [a]
    exact he.le.trans (Finset.single_le_sum (f := fun b => v (c₂ b.1.val))
      (fun _ _ => hv _) (Finset.mem_univ a))
  have he : v x = 0 := Classical.byContradiction fun hn => hx (subset_tsupport v hn)
  rw [he]
  exact sheetWeight_nonneg hr i v hv i x

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
