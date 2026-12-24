import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSheetSum

/-! One finite neighbourhood works for all test weights with the same support. -/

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

theorem sheetSum_branches (i : J₀) (K : Set V) (hc : IsCompact K)
    (hi : K ⊆ (Y₀).chart i) (j : J₀) (x : V) (hx : x ∈ (Y₀).chart j) :
    ∀ᶠ y in 𝓝 x, ∀ v : V → ℝ, (∀ z, v z ≠ 0 → z ∈ K) → sheetSum hr i K v j y =
      ∑ᶠ a : Pieces.Fibre (S₀) j i (c₁ x) ((c₂) ⁻¹' K),
        v (c₂ ((germ (i := j) hx (sheet_inside hr i K hi) a).arrow (c₁ y))) := by
  classical
  let T := (c₂) ⁻¹' K
  have ht : IsCompact T := (c₂).toHomeomorph.isCompact_preimage.mpr hc
  have hT := sheet_inside hr i K hi
  have hx' : c₁ x ∈ D₀ j := hx
  let _ := fibre_finite (S₀) hx' ht hT
  have he : ∀ᶠ z in 𝓝 (c₁ x), ∀ a : Pieces.Fibre (S₀) j i (c₁ x) T,
      (branch hx' hT a z).1 ∈ T → branch hx' hT a z ∈ Pieces.Fibre (S₀) j i z T := by
    apply eventually_all.mpr
    intro a
    filter_upwards [(germ hx' hT a).lift.projects,(germ hx' hT a).side] with z hz hz'
    exact fun h => ⟨h,hz,hz'.2.2⟩
  have h := (c₁).continuous.tendsto x
  filter_upwards [h.eventually (branches_cover (S₀) hx' ht hT),
    h.eventually (branch_injective (S₀) hx' ht hT),h.eventually he,
    (Y₀).chartOpen j |>.mem_nhds hx] with y hcov hinj hy hy' v hv
  have hy₀ : c₁ y ∈ D₀ j := hy'
  let _ := fibre_finite (S₀) hy₀ ht hT
  let _ := Fintype.ofFinite (Pieces.Fibre (S₀) j i (c₁ x) T)
  let _ := Fintype.ofFinite (Pieces.Fibre (S₀) j i (c₁ y) T)
  change (∑ᶠ a : Pieces.Fibre (S₀) j i (c₁ y) T, v (c₂ a.val.1)) =
    ∑ᶠ a : Pieces.Fibre (S₀) j i (c₁ x) T, v (c₂ (branch hx' hT a (c₁ y)).1)
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  symm
  refine Finset.sum_bij_ne_zero (fun a _ h => ⟨_,hy a (hv _ h)⟩)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ _ => rfl)
  · intro a _ _ b _ _ hh
    exact hinj (congrArg Subtype.val hh)
  intro a _ ha
  obtain ⟨b,hb⟩ := hcov a.val a.property
  exact ⟨b,Finset.mem_univ _,by rwa [← hb],Subtype.ext hb.symm⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
