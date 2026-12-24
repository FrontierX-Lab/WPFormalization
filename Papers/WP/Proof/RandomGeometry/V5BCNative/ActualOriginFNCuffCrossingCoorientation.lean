import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNAxialIdealChamberSign
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCutWallOrientation

/-! The actual signs of all crossed-side derivatives are determined by
one choice of orientation of the original physical cuff. -/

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

/-- For one actual lifted cuff, every literal directed path crossing
has the same relation between its chamber direction and its ideal
endpoint signs, up to a single fixed physical coorientation. -/
theorem actual_origin_fn_axial_wall_crossings_common_coorientation
    (hs : IsSimpleCut Γ cut) (L : LiftedWall Γ cut)
    (Q : SL(2, ℝ)) (hQ : L.val = range (conjugateAxis Q))
    {c₀ c₁ : V} (hne : c₀ ≠ c₁)
    (h₀ : L.val ⊆ frontier (CutTree.componentRegion Γ cut c₀))
    (h₁ : L.val ⊆ frontier (CutTree.componentRegion Γ cut c₁)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ {v w : V} (p : (G).Walk v w) (_hp : p.IsPath)
        (d : (G).Dart) (_hd : d ∈ p.darts) (_hD : actualOriginCutDartWall cut d = L)
        (s x y : ℝ) (_hx : x ≠ 0) (_hy : y ≠ 0),
        ((s = 1 ∧ d.fst = c₀ ∧ d.snd = c₁) ∨ (s = -1 ∧ d.fst = c₁ ∧ d.snd = c₀)) →
        K[Q;x] ∈ closure (klein '' CutTree.componentRegion Γ cut v) →
        K[Q;y] ∈ closure (klein '' CutTree.componentRegion Γ cut w) →
          (0 < x ↔ s = ε) ∧ (0 < y ↔ s = -ε) := by
  classical
  let P (c : V) := positiveChamber Γ cut L c
  obtain ⟨κ,hκ,hIdeal⟩ := actual_origin_fn_axial_wall_sign_at_ideal_cusp Γ cut hs L Q hQ
  have hSide : ¬ (P c₀ ↔ P c₁) := positiveChamber_ne_of_common_wall Γ cut hs L hne h₀ h₁
  let ε := if P c₀ then κ else -κ
  have hε : ε = 1 ∨ ε = -1 := by
    dsimp only [ε]
    split <;> rcases hκ with rfl | rfl <;> norm_num
  refine ⟨ε,hε,fun {v w} p hp d hd hD s x y hx hy hDir hX hY => ?_⟩
  have hOrient := actual_origin_cut_path_wall_oriented_from_endpoints cut hs p hp d hd
  rw [hD] at hOrient
  have hX' := (hOrient.1.symm.trans (hIdeal v x hx hX))
  have hY' := (hOrient.2.symm.trans (hIdeal w y hy hY))
  change (P d.fst ↔ 0 < κ*x) at hX'
  change (P d.snd ↔ 0 < κ*y) at hY'
  rcases hDir with ⟨hS,hA,hB⟩ | ⟨hS,hA,hB⟩ <;>
    rw [hA] at hX' <;> rw [hB] at hY' <;> rw [hS] <;>
    by_cases hL : P c₀ <;> by_cases hR : P c₁
  all_goals try (exfalso; exact hSide (iff_of_true hL hR))
  all_goals try (exfalso; exact hSide (iff_of_false hL hR))
  all_goals have hP : (1 : ℝ) ≠ -1 := by norm_num
  all_goals have hN : (-1 : ℝ) ≠ 1 := Ne.symm hP
  all_goals rcases hκ with h | h
  all_goals simp only [ε,hL,h,ite_true,ite_false,one_mul,neg_one_mul,neg_neg,
    neg_pos,hP,hN] at *
  all_goals grind

/-- Regardless of the order of the endpoints, the oriented physical
axial coefficient uses the same ordered crossing rate and the same
overall coorientation sign. -/
theorem actual_origin_fn_axial_rate_with_coorientation (s ε x y : ℝ)
    (hs : s = 1 ∨ s = -1) (he : ε = 1 ∨ ε = -1)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hX : 0 < x ↔ s = ε) (hY : 0 < y ↔ s = -ε) :
    -s*actualOriginCrossingTwistRate x y =
      ε*actualOriginCrossingTwistRate (min x y) (max x y) := by
  have hSwap : actualOriginCrossingTwistRate y x = -actualOriginCrossingTwistRate x y := by
    unfold actualOriginCrossingTwistRate
    rw [add_comm y x,show 2*(y-x) = -(2*(x-y)) by ring,div_neg]
  have hP : (1 : ℝ) ≠ -1 := by norm_num
  have hN : (-1 : ℝ) ≠ 1 := Ne.symm hP
  have hOr : x < 0 ∧ 0 < y ∨ 0 < x ∧ y < 0 := by
    rcases hs with rfl | rfl <;> rcases he with rfl | rfl <;>
      simp only [neg_neg,hP,hN,iff_false,iff_true] at hX hY <;> grind
  rcases hOr with ⟨hn,hp⟩ | ⟨hp,hn⟩
  · have hxy := hn.trans hp
    rw [min_eq_left hxy.le,max_eq_right hxy.le,(hY.mp hp),neg_neg]
  · have hyx := hn.trans hp
    rw [min_eq_right hyx.le,max_eq_left hyx.le,hSwap,(hX.mp hp)]
    ring

end WP.V5.Brownian.BC
