import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallSignBinding

/-! An actual deck translate preserves physical coordinates in its
transported frame, with the fixed corresponding affine sign choice. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 690000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.Geometry.HyperbolicModel.Axial Uniqueness

variable (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)
  (hs : IsSimpleCut Γ cut)

include hs in
/-- Actual deck translations move both genuine chamber and other-wall
sides with a single affine sign change for the fixed original wall. -/
theorem exists_original_deck_wall_side_transport (g : Deck Γ) (L : LiftedWall Γ cut) :
    ∃ τ : Bool,
      (∀ c : Vertex Γ cut,
        positiveChamber Γ cut (moveWall Γ cut g L) (componentAction Γ cut g c) ↔
          if τ then ¬ positiveChamber Γ cut L c else positiveChamber Γ cut L c) ∧
      (∀ M : LiftedWall Γ cut, L ≠ M →
        (positiveOtherWall Γ cut (moveWall Γ cut g L) (moveWall Γ cut g M) ↔
          if τ then ¬ positiveOtherWall Γ cut L M else positiveOtherWall Γ cut L M)) := by
  obtain ⟨i,d,hL⟩ := L.property
  have hNamed : orderedLiftedWall Γ cut i d = L := Subtype.ext hL.symm
  obtain ⟨P,hP,_⟩ := exists_original_lifted_wall_frame Γ cut i d
  rw [hNamed] at hP
  obtain ⟨G,hG⟩ := QuotientGroup.mk_surjective (g : PSL2)
  have hAct (z : ℍ) : (g : PSL2) • z = G • z := by
    change (g : PSL2) • z = (QuotientGroup.mk G : PSL2) • z
    rw [hG]
  have hQ : (moveWall Γ cut g L).val = range (conjugateAxis (G*P)) := by
    change (fun z : ℍ => (g : PSL2) • z) '' L.val = _
    rw [hP,← Set.range_comp]
    exact congrArg range (funext fun t => (hAct (conjugateAxis P t)).trans (by
      simp only [conjugateAxis,mul_smul]))
  obtain ⟨a,ha,hA⟩ := exists_wallValue_frame_sign Γ cut hs L P hP
  obtain ⟨b,hb,hB⟩ := exists_wallValue_frame_sign Γ cut hs (moveWall Γ cut g L) (G*P) hQ
  let U (z : ℍ) : ℝ := (P⁻¹ • z).re
  have hEq (z : ℍ) : ((G*P)⁻¹ • ((g : PSL2) • z)).re = U z := by
    rw [hAct,mul_inv_rev,mul_smul,inv_smul_smul]
  have hNonzero (z : ℍ) (hz : z ∉ L.val) : U z ≠ 0 := by
    intro hZ
    obtain ⟨t,ht⟩ := (mem_range_axis_iff (P⁻¹ • z)).mpr hZ
    apply hz
    rw [hP]
    refine ⟨t,?_⟩
    have he := congrArg (P • ·) ht
    simpa only [conjugateAxis,smul_inv_smul] using he
  have hSign : b = a ∨ b = -a := by
    rcases ha with h | h <;> rcases hb with h' | h' <;> norm_num [h,h']
  have ha₀ : a ≠ 0 := by rcases ha with h | h <;> norm_num [h]
  obtain ⟨τ,hPoint⟩ : ∃ τ : Bool, ∀ z : ℍ, z ∉ L.val →
      (0 < wallValue Γ cut (moveWall Γ cut g L) ((g : PSL2) • z) ↔
        if τ then ¬ 0 < wallValue Γ cut L z else 0 < wallValue Γ cut L z) := by
    rcases hSign with h | h
    · exact ⟨false,fun z _ => by simp only [hB,hEq,h,hA,Bool.false_eq_true,ite_false,U]⟩
    · refine ⟨true,fun z hz => ?_⟩
      rw [hB,hEq,h,hA]
      change 0 < (-a)*U z ↔ ¬ 0 < a*U z
      rw [neg_mul,neg_pos]
      constructor
      · exact fun hn hp => hn.not_gt hp
      · intro hn
        exact lt_of_le_of_ne (le_of_not_gt hn) (mul_ne_zero ha₀ (hNonzero z hz))
  have hWit (S : Set ℍ) (hS : S.Nonempty) (hOff : Disjoint L.val S)
      (hSame : ∀ z w : ℍ, z ∈ S → w ∈ S → (0 < wallValue Γ cut L z ↔ 0 < wallValue Γ cut L w)) :
      (∃ y ∈ (fun z : ℍ => (g : PSL2) • z) '' S, 0 < wallValue Γ cut (moveWall Γ cut g L) y) ↔
        if τ then ¬ (∃ y ∈ S, 0 < wallValue Γ cut L y) else (∃ y ∈ S, 0 < wallValue Γ cut L y) := by
    have hO (z : ℍ) (hz : z ∈ S) : z ∉ L.val := fun hl => Set.disjoint_left.mp hOff hl hz
    cases hτ : τ
    · simp only [Bool.false_eq_true,ite_false]
      constructor
      · rintro ⟨_,⟨z,hz,rfl⟩,hpos⟩
        exact ⟨z,hz,(by simpa [hτ] using (hPoint z (hO z hz)).mp hpos)⟩
      · rintro ⟨z,hz,hpos⟩
        exact ⟨_,mem_image_of_mem _ hz,(hPoint z (hO z hz)).mpr (by simpa [hτ] using hpos)⟩
    · simp only [ite_true]
      constructor
      · rintro ⟨_,⟨z,hz,rfl⟩,hpos⟩ ⟨w,hw,hwpos⟩
        have hzneg : ¬ (0 < wallValue Γ cut L z) := by simpa [hτ] using (hPoint z (hO z hz)).mp hpos
        exact hzneg ((hSame z w hz hw).mpr hwpos)
      · intro hn
        obtain ⟨z,hz⟩ := hS
        exact ⟨_,mem_image_of_mem _ hz,(hPoint z (hO z hz)).mpr (by simpa [hτ] using fun hp => hn ⟨z,hz,hp⟩)⟩
  refine ⟨τ,fun c => ?_,fun M hM => ?_⟩
  · unfold positiveChamber
    rw [componentRegion_move]
    exact hWit _ (componentRegion_nonempty Γ cut c)
      (Set.disjoint_left.mpr (fun z hz hc => ((mem_cutOpen_iff_wallValue Γ cut z).mp hc.1 L)
        ((wallValue_eq_zero_iff Γ cut L z).mpr hz)))
      (fun z w hz hw => same_wall_sign_of_component Γ cut L c hz hw)
  · unfold positiveOtherWall
    change (∃ y ∈ (fun z : ℍ => (g : PSL2) • z) '' M.val,
      0 < wallValue Γ cut (moveWall Γ cut g L) y) ↔ _
    obtain ⟨a,haIso,ha⟩ := native_lifted_wall_isLine Γ cut M
    let hDisj := native_lifted_walls_disjoint Γ cut hs hM
    have hConn : IsPreconnected M.val := ha ▸ isPreconnected_range haIso.continuous
    exact hWit M.val ⟨a 0,ha.subset (mem_range_self 0)⟩ hDisj (fun z w hz hw => by
      rcases WP.Geometry.HyperbolicModel.FiniteCut.same_strict_sign hConn _
        (wallValue_continuous Γ cut L).continuousOn
        (fun x hx he => Set.disjoint_left.mp hDisj ((wallValue_eq_zero_iff Γ cut L x).mp he) hx)
        z w hz hw with ha | ha
      · exact iff_of_true ha.1 ha.2
      · exact iff_of_false ha.1.not_gt ha.2.not_gt)

end WP.V5.Local.CutTree
