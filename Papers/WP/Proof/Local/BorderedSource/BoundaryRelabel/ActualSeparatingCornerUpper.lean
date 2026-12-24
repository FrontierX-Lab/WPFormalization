import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualLiftLineIntersectionCount

/-! A two-segment separating corner can meet at most two old lifted cuff
lines in its actual fundamental path, giving the sharp upper bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint

variable {Γ : SurfaceGroup}

/-- A literal two-segment corner has at most the middle original cuff
lift and the cuff lift containing its closing arm in its written period. -/
theorem actual_separating_corner_axis_intersections_with_cuff_le_two
    (a b c : ActualSimpleOriginalCurve Γ)
    (G : C(ℝ, ℍ)) (hG : ∀ z, G (z + 1) = (c.val.deck : PSL2) • G z)
    (δ : Deck Γ) (s m t u v : ℝ) (hsm : s < m) (hmt : m < t)
    (hMiddle : projection Γ (b.val.axis m) ∈ curveTrace a.val)
    (hFirst : ∀ z ∈ Icc (0 : ℝ) (1 / 2), G z = b.val.axis (s + 2 * z * (t - s)))
    (hSecond : ∀ z ∈ Icc (1 / 2 : ℝ) 1,
      G z = (δ : PSL2) • a.val.axis (u + (2 * z - 1) * (v - u)))
    (hBefore : Disjoint ((projection Γ ∘ b.val.axis) '' Ioo s m) (curveTrace a.val))
    (hAfter : Disjoint ((projection Γ ∘ b.val.axis) '' Ioo m t) (curveTrace a.val)) :
    actualCurveTraceIntersectionCount c a ≤ 2 := by
  classical
  by_cases hNe : curveTrace c.val ≠ curveTrace a.val
  · obtain ⟨_,⟨w,rfl⟩,hw⟩ := hMiddle
    obtain ⟨e,he⟩ := (projection_eq_iff Γ (a.val.axis w) (b.val.axis m)).mp hw
    let L₀ := (fun x : ℍ => (δ : PSL2) • x) '' range a.val.axis
    let L₁ := (fun x : ℍ => (e : PSL2) • x) '' range a.val.axis
    let S := ↥(actualLiftLinesMeetingLoopPeriod a.val G 0)
    have hOnly (L : S) : L.val = L₀ ∨ L.val = L₁ := by
      obtain ⟨d,hD,z,hz,hzRange⟩ := L.property
      obtain ⟨r,hr,rfl⟩ := hzRange
      have hr₁ : r ≤ 1 := by simpa using hr.2
      by_cases h : (1 / 2 : ℝ) ≤ r
      · have hMem : G r ∈ L₀ := ⟨_,mem_range_self _,(hSecond r ⟨h,hr₁⟩).symm⟩
        exact Or.inl (hD.trans
          (original_simple_axis_lift_lines_eq_of_meet a d δ (hD ▸ hz) hMem))
      · have hlt : r < (1 / 2 : ℝ) := lt_of_not_ge h
        let p := s + 2 * r * (t - s)
        have hRead : G r = b.val.axis p := hFirst r ⟨hr.1.le,hlt.le⟩
        have hst := hsm.trans hmt
        have hp : p ∈ Ioo s t := by
          dsimp [p]
          exact ⟨by nlinarith [mul_pos (show 0 < 2 * r by linarith [hr.1]) (sub_pos.mpr hst)],
            by nlinarith [mul_pos (show 0 < 1 - 2 * r by linarith) (sub_pos.mpr hst)]⟩
        have hHit : projection Γ (G r) ∈ curveTrace a.val := by
          obtain ⟨x,hx,hdx⟩ := hD ▸ hz
          exact ⟨x,hx,(projection_smul Γ d x).symm.trans (congrArg (projection Γ) hdx)⟩
        rw [hRead] at hHit
        have hMid : p = m := by
          rcases lt_trichotomy p m with hp' | hEq | hp'
          · exact (Set.disjoint_left.mp hBefore ⟨_,⟨hp.1,hp'⟩,rfl⟩ hHit).elim
          · exact hEq
          · exact (Set.disjoint_left.mp hAfter ⟨_,⟨hp',hp.2⟩,rfl⟩ hHit).elim
        have hMem : G r ∈ L₁ := by
          rw [hRead,hMid]
          exact ⟨a.val.axis w,mem_range_self _,he⟩
        exact Or.inr (hD.trans
          (original_simple_axis_lift_lines_eq_of_meet a d e (hD ▸ hz) hMem))
    let f (L : S) : Bool := decide (L.val = L₀)
    have hf : Injective f := by
      intro x y hx
      have heq : x.val = L₀ ↔ y.val = L₀ := by
        constructor
        · intro hx₀
          exact of_decide_eq_true (hx.symm.trans (decide_eq_true hx₀))
        · intro hy₀
          exact of_decide_eq_true (hx.trans (decide_eq_true hy₀))
      apply Subtype.ext
      by_cases hx₀ : x.val = L₀
      · exact hx₀.trans (heq.mp hx₀).symm
      · exact ((hOnly x).resolve_left hx₀).trans ((hOnly y).resolve_left
          (fun hy₀ => hx₀ (heq.mpr hy₀))).symm
    obtain ⟨ι⟩ := actual_geodesic_intersections_embed_in_period_lift_lines c.val a.val hNe G hG 0
    have hCard := Nat.card_le_card_of_injective (f ∘ ι) (hf.comp ι.injective)
    simpa only [actualCurveTraceIntersectionCount,hNe,ite_false,Nat.card_eq_fintype_card,
      Fintype.card_bool] using hCard
  · simp [actualCurveTraceIntersectionCount,not_ne_iff.mp hNe]

end WP.V5.BoundaryRelabelProposal
