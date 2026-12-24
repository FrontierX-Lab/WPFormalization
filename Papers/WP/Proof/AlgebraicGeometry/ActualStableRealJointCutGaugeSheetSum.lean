import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeInterior

/-! Real traces over actual isomorphisms in a compact part of a target chart. -/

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

def sheetSum (i : J₀) (K : Set V) (v : V → ℝ) (j : J₀) (x : V) : ℝ :=
  Pieces.trace (S₀) j i ((c₂) ⁻¹' K) (fun a => v (c₂ a.1)) (c₁ x)

def sheetWeight (i : J₀) (v : V → ℝ) := sheetSum hr i (tsupport v) v

theorem sheet_compact (K : Set V) (hc : IsCompact K) : IsCompact ((c₂) ⁻¹' K) :=
  (c₂).toHomeomorph.isCompact_preimage.mpr hc

theorem sheet_inside (i : J₀) (K : Set V) (hi : K ⊆ (Y₀).chart i) :
    (c₂) ⁻¹' K ⊆ D₀ i := by
  intro z hz
  have h : c₁ (c₂ z) ∈ D₀ i := hi hz
  rwa [ContinuousLinearEquiv.apply_symm_apply] at h

theorem sheetSum_eq (i : J₀) (K : Set V) (hi : K ⊆ (Y₀).chart i)
    (v : V → ℝ) (j : J₀) {x : V} (hx : x ∈ (Y₀).chart j) :
    sheetSum hr i K v j x =
      ∑ᶠ a : (Q).Sheets j i (c₁ x) ((c₂) ⁻¹' K), v (c₂ a.1.val) := by
  unfold sheetSum Pieces.trace
  symm
  exact finsum_eq_of_bijective (sheetEquiv (S₀) hx (sheet_inside hr i K hi))
    (Equiv.bijective _) (fun _ => rfl)

theorem sheetSum_compatible (i : J₀) (K : Set V) (hi : K ⊆ (Y₀).chart i)
    (v : V → ℝ) (e : Arrow S₀) (x : V) (hx : x ∈ (Y₀).overlap e) :
    sheetSum hr i K v ((Y₀).source e) x =
      sheetSum hr i K v ((Y₀).target e) ((Y₀).arrow e x) := by
  let j := (Y₀).source e
  let k := (Y₀).target e
  let y := (Y₀).arrow e x
  have h₁ := (Y₀).overlapSub e hx
  have h₂ := (Y₀).mapsTo e hx
  have hm : Nonempty ((Q).curve j (c₁ x) ⟶ (Q).curve k (c₁ y)) := by
    apply (overlap_iff S₀ h₁ h₂).mpr
    exact ⟨e,rfl,rfl,hx,((c₁).apply_symm_apply _).symm⟩
  obtain ⟨a⟩ := hm
  let E : (Q).Sheets k i (c₁ y) ((c₂) ⁻¹' K) ≃ (Q).Sheets j i (c₁ x) ((c₂) ⁻¹' K) :=
    { toFun := fun t => ⟨t.1, a ≫ t.2⟩
      invFun := fun t => ⟨t.1, inv a ≫ t.2⟩
      left_inv := fun t => by simp
      right_inv := fun t => by simp }
  rw [sheetSum_eq hr i K hi v _ h₁,sheetSum_eq hr i K hi v _ h₂]
  symm
  exact finsum_eq_of_bijective E E.bijective (fun _ => rfl)

theorem sheetWeight_compatible (i : J₀) (v : V → ℝ) (hi : tsupport v ⊆ (Y₀).chart i)
    (e : Arrow S₀) (x : V) (hx : x ∈ (Y₀).overlap e) :
    sheetWeight hr i v ((Y₀).source e) x =
      sheetWeight hr i v ((Y₀).target e) ((Y₀).arrow e x) :=
  sheetSum_compatible hr i (tsupport v) hi v e x hx

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
