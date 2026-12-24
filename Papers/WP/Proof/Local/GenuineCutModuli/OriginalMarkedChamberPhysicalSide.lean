import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedChamberTransport
import Papers.WP.Proof.Geometry.CofiniteDeckNoncyclic

/-! Read the prescribed physical cuff reversal on the exact chamber
transport, independently of choices of auxiliary lifted walls. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.Geometry.HyperbolicModel.Axial Uniqueness
open WP.Geometry.HyperbolicModel.FiniteCut (same_strict_sign)

variable (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ) (hs : IsSimpleCut Γ cut)

/-- In the cofinite surface no primitive axial lift can be the only lifted
wall, since its exact stabilizer is cyclic and the ambient group is not. -/
theorem exists_other_original_lifted_wall (hArea : area Γ univ ≠ ⊤) (L : LiftedWall Γ cut) :
    ∃ M : LiftedWall Γ cut, L ≠ M := by
  by_contra! hn
  obtain ⟨i,g,hL⟩ := L.property
  have hAll : wallStabilizer Γ cut L = ⊤ := by
    apply top_unique
    intro d _
    exact (mem_wallStabilizer_iff_move Γ cut L d).mpr (hn (moveWall Γ cut d L)).symm
  have hCyc : IsCyclic (Deck Γ) := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨g*(cut i).deck*g⁻¹,(wallStabilizer_eq_primitive_zpowers Γ cut L i g hL).symm.trans hAll⟩
  exact (deck_not_isCyclic_of_finite_area Γ hArea) hCyc

include hs in
private theorem positiveOtherWall_iff_at_point {L M : LiftedWall Γ cut} (hLM : L ≠ M)
    (x : ℍ) (hx : x ∈ M.val) : positiveOtherWall Γ cut L M ↔ 0 < wallValue Γ cut L x := by
  refine ⟨?_,fun h => ⟨x,hx,h⟩⟩
  rintro ⟨y,hy,hPos⟩
  obtain ⟨a,ha,hA⟩ := native_lifted_wall_isLine Γ cut M
  have hConn : IsPreconnected M.val := hA ▸ isPreconnected_range ha.continuous
  have hN (z : ℍ) (hz : z ∈ M.val) : wallValue Γ cut L z ≠ 0 := fun he =>
    Set.disjoint_left.mp (native_lifted_walls_disjoint Γ cut hs hLM)
      ((wallValue_eq_zero_iff Γ cut L z).mp he) hz
  have h := same_strict_sign hConn _ (wallValue_continuous Γ cut L).continuousOn hN y x hy hx
  exact (h.resolve_right (fun he => he.1.not_gt hPos)).2

private theorem positiveChamber_iff_at_point (L : LiftedWall Γ cut) (c : Vertex Γ cut)
    (x : ℍ) (hx : x ∈ componentRegion Γ cut c) : positiveChamber Γ cut L c ↔ 0 < wallValue Γ cut L x := by
  refine ⟨?_,fun h => ⟨x,hx,h⟩⟩
  rintro ⟨y,hy,hh⟩
  exact (same_wall_sign_of_component Γ cut L c hy hx).mp hh

private theorem sign_product_of_signs {x y : ℝ} (h : 0 < x*y) : (0 < x ↔ 0 < y) := by
  rcases mul_pos_iff.mp h with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact iff_of_true hp hq
  · exact iff_of_false hp.not_gt hq.not_gt

private theorem sign_neg_product_of_signs {x y : ℝ} (h : x*y < 0) : (0 < y ↔ ¬ 0 < x) := by
  rcases mul_neg_iff.mp h with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact iff_of_false hq.not_gt (not_not.mpr hp)
  · exact iff_of_true hq hp.not_gt

private theorem strict_product_of_sign_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (0 < a ↔ 0 < b)) : 0 < a*b := by
  rcases lt_or_gt_of_ne ha with hn | hp
  · exact mul_pos_of_neg_of_neg hn (lt_of_le_of_ne (le_of_not_gt (hn.not_gt ∘ h.mpr)) hb)
  · exact mul_pos hp (h.mp hp)

private theorem strict_negative_product_of_neg_sign_iff {a b : ℝ} (hb : b ≠ 0)
    (h : (0 < a ↔ ¬ 0 < b)) (ha : a ≠ 0) : a*b < 0 := by
  rcases lt_or_gt_of_ne ha with hn | hp
  · exact mul_neg_of_neg_of_pos hn (not_not.mp (fun hq => hn.not_gt (h.mpr hq)))
  · exact mul_neg_of_pos_of_neg hp (lt_of_le_of_ne (le_of_not_gt (h.mp hp)) hb)

/-- The signs on the actual positive and negative chamber sides obey the
literal prescribed oriented primitive reversal in any oriented frames. -/
theorem original_marked_chamber_physical_side
    (hArea : area Γ univ ≠ ⊤) (i₀ : Fin m)
    (f : MulAut (Deck Γ)) (δ : Fin m → Deck Γ) (ε : Fin m → Bool)
    (hf : ∀ i, f (cut i).deck = δ i * (if ε i then (cut i).deck⁻¹ else (cut i).deck) * (δ i)⁻¹)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z)
    (σ : LiftedWall Γ cut → Bool)
    (hW : ∀ L M : LiftedWall Γ cut, L ≠ M →
      (positiveOtherWall Γ cut (markedLiftedWallEquiv Γ cut hs f δ ε hf L)
          (markedLiftedWallEquiv Γ cut hs f δ ε hf M) ↔
        if σ L then ¬ positiveOtherWall Γ cut L M else positiveOtherWall Γ cut L M))
    (i : Fin m) (d : Deck Γ) (P Q : SL(2,ℝ))
    (hP : (orderedLiftedWall Γ cut i d).val = range (conjugateAxis P))
    (hQ : (orderedLiftedWall Γ cut i (f d*δ i)).val = range (conjugateAxis Q))
    (hPP : ∀ z : ℍ, ((d*(cut i).deck*d⁻¹ : Deck Γ) : PSL2) • (P • z) = P • (diagonal (cut i).period • z))
    (hQQ : ∀ z : ℍ, (((f d*δ i)*(cut i).deck*(f d*δ i)⁻¹ : Deck Γ) : PSL2) • (Q • z) =
      Q • (diagonal (cut i).period • z))
    (c : Vertex Γ cut) (x : ℍ) (hx : x ∈ componentRegion Γ cut c)
    (y : ℍ) (hy : y ∈ componentRegion Γ cut (signedLiftedWallChamberEquiv Γ cut hs
      (exists_incident_lifted_wall Γ cut hs i₀) (markedLiftedWallEquiv Γ cut hs f δ ε hf) σ hW c)) :
    0 < (if ε i then (-1 : ℝ) else 1)*(P⁻¹ • x).re*(Q⁻¹ • y).re := by
  let L := orderedLiftedWall Γ cut i d
  let W := markedLiftedWallEquiv Γ cut hs f δ ε hf
  let E := signedLiftedWallChamberEquiv Γ cut hs (exists_incident_lifted_wall Γ cut hs i₀) W σ hW
  have hWL : W L = orderedLiftedWall Γ cut i (f d*δ i) := markedLiftedWallEquiv_ordered Γ cut hs f δ ε hf i d
  obtain ⟨M,hLM⟩ := exists_other_original_lifted_wall Γ cut hArea L
  obtain ⟨j,e,hM⟩ := M.property
  have hNamed : orderedLiftedWall Γ cut j e = M := Subtype.ext hM.symm
  subst M
  let M := orderedLiftedWall Γ cut j e
  have hWM : W M = orderedLiftedWall Γ cut j (f e*δ j) := markedLiftedWallEquiv_ordered Γ cut hs f δ ε hf j e
  obtain ⟨a,ha,hA⟩ := exists_wallValue_frame_sign Γ cut hs L P hP
  obtain ⟨b,hb,hB⟩ := exists_wallValue_frame_sign Γ cut hs (W L) Q (hWL.symm ▸ hQ)
  obtain ⟨u,hu⟩ : M.val.Nonempty := ⟨(e : PSL2) • (cut j).axis 0,mem_image_of_mem _ (mem_range_self 0)⟩
  obtain ⟨v,hv⟩ : (W M).val.Nonempty := hWM.symm ▸ (show (orderedLiftedWall Γ cut j (f e*δ j)).val.Nonempty from
    ⟨((f e*δ j : Deck Γ) : PSL2) • (cut j).axis 0,mem_image_of_mem _ (mem_range_self 0)⟩)
  have hPair := original_marked_two_lifted_walls_sign Γ cut hs f δ ε hf F hF hAct i j d e hLM
    P Q hP hQ hPP hQQ u hu v (hWM ▸ hv)
  let s : ℝ := if ε i then -1 else 1
  have hs' : s = 1 ∨ s = -1 := by cases h : ε i <;> simp [s,h]
  have hCompare : a*b = s ∨ a*b = -s := by
    rcases ha with h | h <;> rcases hb with h' | h' <;> rcases hs' with h'' | h'' <;> norm_num [h,h',h'']
  have hAtWall := hW L M hLM
  rw [positiveOtherWall_iff_at_point Γ cut hs (fun h => hLM (W.injective h)) v hv,
    positiveOtherWall_iff_at_point Γ cut hs hLM u hu,hA,hB] at hAtWall
  have hAtChamber := signedLiftedWallChamberEquiv_positive Γ cut hs (exists_incident_lifted_wall Γ cut hs i₀)
    W σ hW c L
  rw [positiveChamber_iff_at_point Γ cut (W L) (E c) y hy,
    positiveChamber_iff_at_point Γ cut L c x hx,hA,hB] at hAtChamber
  have hr (R : SL(2,ℝ)) (N : LiftedWall Γ cut) (hR : N.val = range (conjugateAxis R))
      (z : ℍ) (hz : z ∈ cutOpen Γ cut) : (R⁻¹ • z).re ≠ 0 := by
    intro hZero
    obtain ⟨t,ht⟩ := (mem_range_axis_iff (R⁻¹ • z)).mpr hZero
    have hEq := congrArg (R • ·) ht
    have hMem : z ∈ N.val := by
      rw [hR]
      exact ⟨t,by simpa only [conjugateAxis,smul_inv_smul] using hEq⟩
    exact ((mem_cutOpen_iff_wallValue Γ cut z).mp hz N) ((wallValue_eq_zero_iff Γ cut N z).mpr hMem)
  have hx₀ := mul_ne_zero (show a ≠ 0 by rcases ha with h | h <;> norm_num [h]) (hr P L hP x hx.1)
  have hy₀ := mul_ne_zero (show b ≠ 0 by rcases hb with h | h <;> norm_num [h]) (hr Q (W L) (hWL.symm ▸ hQ) y hy.1)
  rcases hCompare with hab | hab
  · have hTrue : (0 < b*(Q⁻¹ • v).re ↔ 0 < a*(P⁻¹ • u).re) := sign_product_of_signs (by
      rw [show (b*(Q⁻¹ • v).re)*(a*(P⁻¹ • u).re) = (a*b)*(P⁻¹ • u).re*(Q⁻¹ • v).re by ring,hab]
      exact hPair)
    have hσ : σ L = false := by
      cases he : σ L
      · rfl
      · simp only [he,ite_true] at hAtWall
        tauto
    simp only [hσ,Bool.false_eq_true,ite_false] at hAtChamber
    have h := strict_product_of_sign_iff hx₀ hy₀ hAtChamber.symm
    rwa [show (a*(P⁻¹ • x).re)*(b*(Q⁻¹ • y).re) = (a*b)*(P⁻¹ • x).re*(Q⁻¹ • y).re by ring,hab] at h
  · have hTrue : (0 < b*(Q⁻¹ • v).re ↔ ¬ 0 < a*(P⁻¹ • u).re) := sign_neg_product_of_signs (by
      rw [show (a*(P⁻¹ • u).re)*(b*(Q⁻¹ • v).re) = (a*b)*(P⁻¹ • u).re*(Q⁻¹ • v).re by ring,hab]
      linarith only [hPair])
    have hσ : σ L = true := by
      cases he : σ L
      · simp only [he,Bool.false_eq_true,ite_false] at hAtWall
        tauto
      · rfl
    simp only [hσ,ite_true] at hAtChamber
    have h := strict_negative_product_of_neg_sign_iff hx₀ hAtChamber hy₀
    rw [show (b*(Q⁻¹ • y).re)*(a*(P⁻¹ • x).re) = (a*b)*(P⁻¹ • x).re*(Q⁻¹ • y).re by ring,hab] at h
    linarith only [h]

end WP.V5.Local.CutTree
