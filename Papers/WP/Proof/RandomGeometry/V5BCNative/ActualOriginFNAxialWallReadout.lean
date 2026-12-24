import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCuffCrossingCoorientation
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCuffInsertionInvariance
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNPeriodEndpointJets

/-! The actual marked side-path determines the signed physical derivative
at a fixed lifted cuff. The two ideal endpoints and its cut chambers
determine when that cuff contributes and the sign of its contribution. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology SimpleGraph
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet

variable (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)

local notation "G" => dualGraph Γ cut
local notation "V" => Vertex Γ cut
local notation "K[" Q ";" x "]" =>
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal x)

/-- The actual list of walls crossed by a simple cut path contains the
given wall exactly when its finite ideal endpoints are on different sides
in the same axial frame. -/
theorem actual_origin_fn_axial_wall_mem_iff_opposite_poles
    (hs : IsSimpleCut Γ cut) (L : LiftedWall Γ cut)
    (Q : SL(2, ℝ)) (hQ : L.val = range (conjugateAxis Q))
    {c₀ c₁ v w : V} (hne : c₀ ≠ c₁)
    (h₀ : L.val ⊆ frontier (CutTree.componentRegion Γ cut c₀))
    (h₁ : L.val ⊆ frontier (CutTree.componentRegion Γ cut c₁))
    (p : (G).Walk v w) (hp : p.IsPath) (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hX : K[Q;x] ∈ closure (klein '' CutTree.componentRegion Γ cut v))
    (hY : K[Q;y] ∈ closure (klein '' CutTree.componentRegion Γ cut w)) :
    L ∈ p.darts.map (actualOriginCutDartWall cut) ↔ (x < 0 ∧ 0 < y) ∨ (y < 0 ∧ 0 < x) := by
  rw [actual_origin_cut_walk_wall_mem_iff_edge cut hs L hne h₀ h₁ p,
    actual_origin_cut_path_edge_iff_separates Γ cut hs L hne h₀ h₁ p hp]
  obtain ⟨s,hs,hSign⟩ := actual_origin_fn_axial_wall_sign_at_ideal_cusp Γ cut hs L Q hQ
  rw [hSign v x hx hX,hSign w y hy hY]
  rcases hs with rfl | rfl
  · simp only [one_mul]
    grind
  · simp only [neg_one_mul,neg_pos]
    grind

/-- The coefficient of a real marked wall insertion is obtained in its
own axial frame by ordering the two finite cusp poles. The common sign
depends only on the two actual adjacent components of the wall. -/
theorem actual_origin_fn_cooriented_wall_lambda_insertion
    (hs : IsSimpleCut Γ cut) (L : LiftedWall Γ cut)
    (Q : SL(2, ℝ)) (hQ : L.val = range (conjugateAxis Q))
    {c₀ c₁ : V} (hne : c₀ ≠ c₁)
    (h₀ : L.val ⊆ frontier (CutTree.componentRegion Γ cut c₀))
    (h₁ : L.val ⊆ frontier (CutTree.componentRegion Γ cut c₁)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ {v w : V} (p : (G).Walk v w) (_hp : p.IsPath)
        (d : (G).Dart) (_hd : d ∈ p.darts) (_hD : actualOriginCutDartWall cut d = L)
        (s : ℝ)
        (_hS : (s = 1 ∧ d.fst = c₀ ∧ d.snd = c₁) ∨
          (s = -1 ∧ d.fst = c₁ ∧ d.snd = c₀))
        (M N A : SL(2, ℝ)) (l : ℝ) (k : ℤ)
        (_hA : A = Q * (diagonal l) ^ k ∨ A = -(Q * (diagonal l) ^ k))
        (x y : ℝ) (_hx : x ≠ 0) (_hy : y ≠ 0)
        (_hM : (M * Q) 1 0 ≠ 0) (_hN : (N * Q) 1 0 ≠ 0)
        (_hMx : actualOriginCuspRowPosition (M * Q) = x)
        (_hNy : actualOriginCuspRowPosition (N * Q) = y)
        (_hX : K[Q;x] ∈ closure (klein '' CutTree.componentRegion Γ cut v))
        (_hY : K[Q;y] ∈ closure (klein '' CutTree.componentRegion Γ cut w)),
        actualOriginCuffLambdaInsertion M N (A,s) =
          ε * actualOriginCrossingTwistRate (min x y) (max x y) := by
  obtain ⟨ε,hε,hSign⟩ := actual_origin_fn_axial_wall_crossings_common_coorientation
    Γ cut hs L Q hQ hne h₀ h₁
  refine ⟨ε,hε,fun {v w} p hp d hd hD s hS M N A l k hA x y hx hy hM hN hMx hNy hX hY => ?_⟩
  obtain ⟨hx',hy'⟩ := hSign p hp d hd hD s x y hx hy hS hX hY
  have hDiff : x ≠ y := by
    intro he
    have hNo : ε ≠ -ε := by
      rcases hε with rfl | rfl <;> norm_num
    have hs' : s = 1 ∨ s = -1 := hS.imp And.left And.left
    have he' : s = ε ∨ s = -ε := by
      rcases hs' with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
    rcases he' with hPos | hNeg
    · exact hNo (hPos.symm.trans (hy'.mp (he ▸ hx'.mpr hPos)))
    · exact hNo ((hx'.mp (he.symm ▸ hy'.mpr hNeg)).symm.trans hNeg)
  have hRow (U : SL(2, ℝ)) (z : ℝ) (hU : U 1 0 ≠ 0)
      (he : actualOriginCuspRowPosition U = z) : U 1 1 = -z * U 1 0 := by
    unfold actualOriginCuspRowPosition at he
    have h := congrArg (fun t : ℝ => t * U 1 0) he
    simp only [neg_mul,div_mul_cancel₀ _ hU] at h
    linarith only [h]
  rw [actual_origin_fn_cuff_insertion_axial_frame_invariant M N Q l s k A hA,
    actual_origin_fn_cuff_lambda_insertion_axis_readout M N Q s x y hDiff hM hN
      (hRow _ _ hM hMx) (hRow _ _ hN hNy)]
  exact actual_origin_fn_axial_rate_with_coorientation s ε x y
    (hS.imp And.left And.left) hε hx hy hx' hy'

end WP.V5.Brownian.BC
