import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCuffCrossingCoorientation
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedDeckSideTransport

/-! One physical coorientation controls all original deck translates of
a literal cuff wall and all its signed ideal-side insertion rates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

variable (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)

local notation "G" => dualGraph Γ cut
local notation "V" => Vertex Γ cut

private theorem moved_chamber_positivity_iff (hs : IsSimpleCut Γ cut)
    (L : LiftedWall Γ cut) (g : Deck Γ) (v w : V) :
    (positiveChamber Γ cut (moveWall Γ cut g L) (g • v) ↔
      positiveChamber Γ cut (moveWall Γ cut g L) (g • w)) ↔
      (positiveChamber Γ cut L v ↔ positiveChamber Γ cut L w) := by
  classical
  obtain ⟨τ,hMove,_⟩ := exists_original_deck_wall_side_transport Γ cut hs g L
  change (positiveChamber Γ cut (moveWall Γ cut g L) (componentAction Γ cut g v) ↔
    positiveChamber Γ cut (moveWall Γ cut g L) (componentAction Γ cut g w)) ↔ _
  rw [hMove v,hMove w]
  cases τ <;> simp
  all_goals tauto

/-- The signed original twist dart has one actual physical coorientation
at all deck lifts. The real endpoints are read in the corresponding
translates of the same axial frame. -/
theorem actual_origin_fn_all_lifted_wall_crossings_common_coorientation
    (hs : IsSimpleCut Γ cut) (L : LiftedWall Γ cut)
    (Q : SL(2, ℝ)) (hQ : L.val = range (conjugateAxis Q))
    {c₀ c₁ : V} (hne : c₀ ≠ c₁)
    (h₀ : L.val ⊆ frontier (CutTree.componentRegion Γ cut c₀))
    (h₁ : L.val ⊆ frontier (CutTree.componentRegion Γ cut c₁)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ (g : Deck Γ) {v w : V} (p : (G).Walk v w) (_hp : p.IsPath)
        (d : (G).Dart) (_hd : d ∈ p.darts)
        (_hD : actualOriginCutDartWall cut d = moveWall Γ cut g L)
        (s x y : ℝ) (_hx : x ≠ 0) (_hy : y ≠ 0),
        ((s = 1 ∧ g • c₀ = d.fst ∧ g • c₁ = d.snd) ∨
          (s = -1 ∧ g • c₁ = d.fst ∧ g • c₀ = d.snd)) →
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal x) ∈
          closure (klein '' CutTree.componentRegion Γ cut (g⁻¹ • v)) →
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal y) ∈
          closure (klein '' CutTree.componentRegion Γ cut (g⁻¹ • w)) →
        (0 < x ↔ s = ε) ∧ (0 < y ↔ s = -ε) := by
  classical
  let P (c : V) := positiveChamber Γ cut L c
  obtain ⟨κ,hκ,hIdeal⟩ := actual_origin_fn_axial_wall_sign_at_ideal_cusp Γ cut hs L Q hQ
  have hSides : ¬ (P c₀ ↔ P c₁) := positiveChamber_ne_of_common_wall Γ cut hs L hne h₀ h₁
  let ε := if P c₀ then κ else -κ
  have hε : ε = 1 ∨ ε = -1 := by
    dsimp only [ε]
    split <;> rcases hκ with rfl | rfl <;> norm_num
  refine ⟨ε,hε,fun g {v w} p hp d hd hD s x y hx hy hDir hX hY => ?_⟩
  have hDir' := actual_origin_cut_path_wall_oriented_from_endpoints cut hs p hp d hd
  rw [hD] at hDir'
  have hRead (v w : V) :
      (positiveChamber Γ cut (moveWall Γ cut g L) v ↔
        positiveChamber Γ cut (moveWall Γ cut g L) w) ↔ (P (g⁻¹ • v) ↔ P (g⁻¹ • w)) := by
    simpa only [P,smul_inv_smul] using
      moved_chamber_positivity_iff Γ cut hs L g (g⁻¹ • v) (g⁻¹ • w)
  have hX' := ((hRead v d.fst).mp hDir'.1).symm.trans (hIdeal (g⁻¹ • v) x hx hX)
  have hY' := ((hRead w d.snd).mp hDir'.2).symm.trans (hIdeal (g⁻¹ • w) y hy hY)
  change (P (g⁻¹ • d.fst) ↔ 0 < κ*x) at hX'
  change (P (g⁻¹ • d.snd) ↔ 0 < κ*y) at hY'
  rcases hDir with ⟨hS,hA,hB⟩ | ⟨hS,hA,hB⟩ <;>
    rw [←hA,inv_smul_smul] at hX' <;> rw [←hB,inv_smul_smul] at hY' <;> rw [hS] <;>
    by_cases hL : P c₀ <;> by_cases hR : P c₁
  all_goals try (exfalso; exact hSides (iff_of_true hL hR))
  all_goals try (exfalso; exact hSides (iff_of_false hL hR))
  all_goals have hP : (1 : ℝ) ≠ -1 := by norm_num
  all_goals have hN : (-1 : ℝ) ≠ 1 := Ne.symm hP
  all_goals rcases hκ with h | h
  all_goals simp only [ε,hL,h,ite_true,ite_false,one_mul,neg_one_mul,neg_neg,
    neg_pos,hP,hN] at *
  all_goals grind

/-- Pull the true ideal corner of an actual translated physical chamber
back to the same endpoint in the unshifted cuff frame. -/
theorem actual_origin_fn_ideal_chamber_deck_pullback
    (g : Deck Γ) (D Q : SL(2, ℝ)) (hD : (QuotientGroup.mk D : PSL2) = (g : PSL2))
    (v : V) (x : ℝ)
    (hX : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (D * Q)) (finiteKleinIdeal x) ∈
      closure (klein '' CutTree.componentRegion Γ cut v)) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal x) ∈
      closure (klein '' CutTree.componentRegion Γ cut (g⁻¹ • v)) := by
  let G₀ := Matrix.SpecialLinearGroup.mapGL ℝ D⁻¹
  let W := klein '' CutTree.componentRegion Γ cut v
  have hW : W ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨z,_,rfl⟩
    simpa only [mem_closedBall,dist_zero_right] using (klein_norm_lt_one z).le
  let u := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (D * Q)) (finiteKleinIdeal x)
  have hU : u ∈ closure W := hX
  have hMem : kleinAction G₀ u ∈ closure (kleinAction G₀ '' W) := by
    rw [←kleinAction_image_closure _ _ hW]
    exact mem_image_of_mem _ hU
  have hK : kleinAction G₀ u =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal x) := by
    have hBall : finiteKleinIdeal x ∈ closedBall (0 : ℂ) 1 := by
      simp only [mem_closedBall,dist_zero_right,finiteKleinIdeal_norm,le_refl]
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ D⁻¹)
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (D * Q)) (finiteKleinIdeal x)) = _
    rw [←slKleinAction_mul_closed _ _ hBall,inv_mul_cancel_left]
  have hImg : kleinAction G₀ '' W = klein '' CutTree.componentRegion Γ cut (g⁻¹ • v) := by
    change kleinAction G₀ '' (klein '' CutTree.componentRegion Γ cut v) =
      klein '' CutTree.componentRegion Γ cut (componentAction Γ cut g⁻¹ v)
    rw [componentRegion_move, image_image, image_image]
    apply image_congr
    intro z _
    change kleinAction G₀ (klein z) = klein ((↑(g⁻¹) : PSL2) • z)
    rw [kleinAction_klein]
    change klein ((QuotientGroup.mk D⁻¹ : PSL2) • z) = _
    rw [QuotientGroup.mk_inv,hD,Subgroup.coe_inv]
  rwa [hK,hImg] at hMem

/-- The same cuff coorientation applies to each actual signed dart when
its poles are measured in its own translated physical axial frame. -/
theorem actual_origin_fn_lifted_cuff_coorientation_in_actual_frames
    (hs : IsSimpleCut Γ cut) (L : LiftedWall Γ cut)
    (Q : SL(2, ℝ)) (hQ : L.val = range (conjugateAxis Q))
    {c₀ c₁ : V} (hne : c₀ ≠ c₁)
    (h₀ : L.val ⊆ frontier (CutTree.componentRegion Γ cut c₀))
    (h₁ : L.val ⊆ frontier (CutTree.componentRegion Γ cut c₁)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ (g : Deck Γ) (D : SL(2, ℝ)) (_hD : (QuotientGroup.mk D : PSL2) = (g : PSL2))
        {v w : V} (p : (G).Walk v w) (_hp : p.IsPath)
        (d : (G).Dart) (_hd : d ∈ p.darts) (_hDart :
          actualOriginCutDartWall cut d = moveWall Γ cut g L)
        (s x y : ℝ) (_hx : x ≠ 0) (_hy : y ≠ 0),
        ((s = 1 ∧ g • c₀ = d.fst ∧ g • c₁ = d.snd) ∨
          (s = -1 ∧ g • c₁ = d.fst ∧ g • c₀ = d.snd)) →
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (D * Q)) (finiteKleinIdeal x) ∈
          closure (klein '' CutTree.componentRegion Γ cut v) →
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (D * Q)) (finiteKleinIdeal y) ∈
          closure (klein '' CutTree.componentRegion Γ cut w) →
        (0 < x ↔ s = ε) ∧ (0 < y ↔ s = -ε) := by
  obtain ⟨ε,hε,hRate⟩ := actual_origin_fn_all_lifted_wall_crossings_common_coorientation
    Γ cut hs L Q hQ hne h₀ h₁
  refine ⟨ε,hε,fun g D hD {v w} p hp d hd hDart s x y hx hy hDir hX hY => ?_⟩
  exact hRate g p hp d hd hDart s x y hx hy hDir
    (actual_origin_fn_ideal_chamber_deck_pullback Γ cut g D Q hD v x hX)
    (actual_origin_fn_ideal_chamber_deck_pullback Γ cut g D Q hD w y hY)

end WP.V5.Brownian.BC
