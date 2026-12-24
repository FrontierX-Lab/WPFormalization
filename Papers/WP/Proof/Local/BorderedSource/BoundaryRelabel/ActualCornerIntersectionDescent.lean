import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualLiftLineIntersectionCount

/-! The primitive axis of the original corner loop meets the target curve
strictly fewer times when its second arc was chosen with at most half the
remaining original intersections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.ConformalWitness.RootedGeodesics

variable {Γ : SurfaceGroup}

private theorem affine_phase_mem_open (u v p : ℝ) (h : u ≠ v) (hp : 0 < p) (hP : p < 1) :
    u+p*(v - u) ∈ uIoo u v := by
  rcases lt_or_gt_of_ne h with h' | h'
  · exact mem_uIoo_of_lt
      (by nlinarith [mul_pos hp (sub_pos.mpr h')])
      (by nlinarith [mul_pos (sub_pos.mpr hP) (sub_pos.mpr h')])
  · exact mem_uIoo_of_gt
      (by nlinarith [mul_pos (sub_pos.mpr hP) (sub_pos.mpr h')])
      (by nlinarith [mul_pos hp (sub_pos.mpr h')])

/-- Use the period starting at the first join of the two arms. All hits
along the shifted target arm then belong to one literal target lift. -/
theorem actual_corner_axis_intersections_le_shorter_arc_hits
    (a b c : ActualSimpleOriginalCurve Γ) (hNe : curveTrace c.val ≠ curveTrace b.val)
    (G : C(ℝ, ℍ)) (hG : ∀ t, G (t + 1) = (c.val.deck : PSL2) • G t)
    (hSimple : InjOn (projection Γ ∘ G) (Ico 0 1))
    (d : Deck Γ) (s t u v : ℝ) (huv : u ≠ v) (K : Finset (OrbitSurface Γ))
    (hFirst : ∀ z ∈ Icc (0 : ℝ) (1 / 2), G z = b.val.axis (s + 2 * z * (t - s)))
    (hSecond : ∀ z ∈ Icc (1 / 2 : ℝ) 1,
      G z = (d : PSL2) • a.val.axis (u + (2 * z - 1) * (v - u)))
    (hCount : ∀ z ∈ uIoo u v, projection Γ (a.val.axis z) ∈ curveTrace b.val →
      projection Γ (a.val.axis z) ∈ K) :
    actualCurveTraceIntersectionCount c b ≤ K.card + 1 := by
  let L₀ := (fun z : ℍ => (c.val.deck : PSL2) • z) '' range b.val.axis
  let η := (1 / 2 : ℝ)
  let U := G '' Ioc η (η + 1)
  have hPer : Periodic (projection Γ ∘ G) 1 := by
    intro z
    change projection Γ (G (z + 1)) = projection Γ (G z)
    rw [hG]
    exact projection_smul Γ c.val.deck _
  have hInj : InjOn (projection Γ) U := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    have hx' : x-η ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.1.le,by linarith [hx.2]⟩
    have hy' : y-η ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.1.le,by linarith [hy.2]⟩
    have hEq : (projection Γ ∘ G) (η+(x-η)) = (projection Γ ∘ G) (η+(y-η)) := by
      change projection Γ (G (η+(x-η))) = projection Γ (G (η+(y-η)))
      rw [show η+(x-η) = x by ring, show η+(y-η) = y by ring]
      exact h
    rcases periodic_shift_closed_fibers one_pos hPer hSimple η _ _ hx' hy' hEq with he | he | he
    · exact congrArg G (by linarith)
    · linarith [he.1,hx.1]
    · linarith [he.2,hy.1]
  have hExc (z : ℝ) (hz : z ∈ Icc (1 : ℝ) (η + 1)) : G z ∈ L₀ := by
    have hUpper : z ≤ (1 / 2 : ℝ) + 1 := hz.2
    have hBand : z - 1 ∈ Icc (0 : ℝ) (1 / 2) := ⟨sub_nonneg.mpr hz.1,by linarith⟩
    have hRead : G z = (c.val.deck : PSL2) • b.val.axis (s + 2 * (z - 1) * (t - s)) := by
      have h := hG (z - 1)
      rw [sub_add_cancel,hFirst _ hBand] at h
      exact h
    exact ⟨_,mem_range_self _,hRead.symm⟩
  apply actual_geodesic_intersection_count_le_of_lift_line_cover c b hNe G hG η K L₀ hInj
  intro L hL hNotL z hz
  obtain ⟨e,he,_⟩ := hL
  obtain ⟨q,hq,rfl⟩ := hz.2
  have hqOne : q < 1 := by
    by_contra! h
    exact hNotL (he.trans (original_simple_axis_lift_lines_eq_of_meet b e c.val.deck
      (he ▸ hz.1) (hExc q ⟨h,hq.2⟩)))
  have hBand : q ∈ Icc (1 / 2 : ℝ) 1 := ⟨hq.1.le,hqOne.le⟩
  have hAbove : (1 / 2 : ℝ) < q := hq.1
  have hPhase : u + (2 * q - 1) * (v - u) ∈ uIoo u v :=
    affine_phase_mem_open u v (2 * q - 1) huv (by linarith) (by linarith)
  have hProj : projection Γ (G q) = projection Γ (a.val.axis (u + (2 * q - 1) * (v - u))) := by
    rw [hSecond q hBand]
    exact projection_smul Γ d _
  have hHit : projection Γ (G q) ∈ curveTrace b.val := by
    obtain ⟨w,hw,hwq⟩ := he ▸ hz.1
    exact ⟨w,hw,(projection_smul Γ e w).symm.trans (congrArg (projection Γ) hwq)⟩
  rw [hProj] at hHit ⊢
  exact hCount _ hPhase hHit

/-- The half-budget for the selected actual cuff arc gives strict descent in
the number of intersections with the same target. -/
theorem actual_corner_axis_strict_intersection_descent
    (a b c : ActualSimpleOriginalCurve Γ) (hNe : curveTrace c.val ≠ curveTrace b.val)
    (G : C(ℝ, ℍ)) (hG : ∀ t, G (t + 1) = (c.val.deck : PSL2) • G t)
    (hSimple : InjOn (projection Γ ∘ G) (Ico 0 1))
    (d : Deck Γ) (s t u v : ℝ) (huv : u ≠ v) (K : Finset (OrbitSurface Γ))
    (hFirst : ∀ z ∈ Icc (0 : ℝ) (1 / 2), G z = b.val.axis (s + 2 * z * (t - s)))
    (hSecond : ∀ z ∈ Icc (1 / 2 : ℝ) 1,
      G z = (d : PSL2) • a.val.axis (u + (2 * z - 1) * (v - u)))
    (hCount : ∀ z ∈ uIoo u v, projection Γ (a.val.axis z) ∈ curveTrace b.val →
      projection Γ (a.val.axis z) ∈ K)
    (hBudget : 2 * K.card + 2 ≤ actualCurveTraceIntersectionCount a b) :
    actualCurveTraceIntersectionCount c b < actualCurveTraceIntersectionCount a b := by
  have h := actual_corner_axis_intersections_le_shorter_arc_hits
    a b c hNe G hG hSimple d s t u v huv K hFirst hSecond hCount
  omega

/-- On the period anchored at the start of the first arm, the cuff arm
and the intervening corner belong to a single actual cuff lift. -/
theorem actual_corner_axis_intersections_with_cuff_le_one
    (a b c : ActualSimpleOriginalCurve Γ)
    (G : C(ℝ, ℍ)) (hG : ∀ z, G (z + 1) = (c.val.deck : PSL2) • G z)
    (δ : Deck Γ) (s t u v : ℝ) (hst : s < t)
    (hFirst : ∀ z ∈ Icc (0 : ℝ) (1 / 2), G z = b.val.axis (s + 2 * z * (t - s)))
    (hSecond : ∀ z ∈ Icc (1 / 2 : ℝ) 1,
      G z = (δ : PSL2) • a.val.axis (u + (2 * z - 1) * (v - u)))
    (hAway : Disjoint ((projection Γ ∘ b.val.axis) '' Ioo s t) (curveTrace a.val)) :
    actualCurveTraceIntersectionCount c a ≤ 1 := by
  classical
  by_cases hNe : curveTrace c.val ≠ curveTrace a.val
  · let L₀ := (fun x : ℍ => (δ : PSL2) • x) '' range a.val.axis
    let S := ↥(actualLiftLinesMeetingLoopPeriod a.val G 0)
    have hOnly (L : S) : L.val = L₀ := by
      obtain ⟨d,hD,z,hz,hzRange⟩ := L.property
      obtain ⟨r,hr,rfl⟩ := hzRange
      have hBand : r ∈ Icc (1 / 2 : ℝ) 1 := by
        refine ⟨?_,by simpa using hr.2⟩
        by_contra! h
        have hRead := hFirst r ⟨hr.1.le,h.le⟩
        have hParam : s + 2 * r * (t - s) ∈ Ioo s t :=
          ⟨by nlinarith [mul_pos (show 0 < 2*r by linarith [hr.1]) (sub_pos.mpr hst)],
           by nlinarith [mul_pos (show 0 < 1-2*r by linarith) (sub_pos.mpr hst)]⟩
        have hHit : projection Γ (G r) ∈ curveTrace a.val := by
          obtain ⟨x,hx,he⟩ := hD ▸ hz
          exact ⟨x,hx,(projection_smul Γ d x).symm.trans
            (congrArg (projection Γ) he)⟩
        rw [hRead] at hHit
        exact Set.disjoint_left.mp hAway ⟨_,hParam,rfl⟩ hHit
      have hMem : G r ∈ L₀ := ⟨_,mem_range_self _,(hSecond r hBand).symm⟩
      exact hD.trans (original_simple_axis_lift_lines_eq_of_meet a d δ (hD ▸ hz) hMem)
    have : Subsingleton S := ⟨fun x y => Subtype.ext ((hOnly x).trans (hOnly y).symm)⟩
    obtain ⟨f⟩ := actual_geodesic_intersections_embed_in_period_lift_lines c.val a.val hNe G hG 0
    have hSize : Nat.card S ≤ 1 := (Finite.card_le_one_iff_subsingleton (α := S)).mpr inferInstance
    have hCard := (Nat.card_le_card_of_injective f f.injective).trans hSize
    simpa only [actualCurveTraceIntersectionCount,hNe,ite_false] using hCard
  · have hEq := not_ne_iff.mp hNe
    simp [actualCurveTraceIntersectionCount,hEq]

end WP.V5.BoundaryRelabelProposal
