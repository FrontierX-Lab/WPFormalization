import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualLocalJordanSideVertex

/-! The two sides of the actual straightened Jordan replacement are
exactly the two new labelled fine vertices of its original chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open Set Function Metric Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.PantsCluster
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.GlobalFactory

private theorem four_puncture_plane_meets_jordan_side (E : ℂ ≃ₜ ℂ) (inside : Bool) :
    ∃ p : fourPuncturePlane, if inside then ‖E.symm p.val‖ < 1 else 1 < ‖E.symm p.val‖ := by
  let a (n : ℕ) : ℝ := if inside then ((n:ℝ)+2)⁻¹ else (n:ℝ)+2
  have hInj : Injective a := by
    intro i j h
    cases inside
    · exact_mod_cast (add_right_cancel (by simpa only [a,Bool.false_eq_true,ite_false] using h) : (i:ℝ) = j)
    · have h₁ : ((i:ℝ)+2)⁻¹ = ((j:ℝ)+2)⁻¹ := by simpa only [a,ite_true] using h
      have h₂ : (i:ℝ) + 2 = (j:ℝ) + 2 := inv_injective h₁
      exact_mod_cast (add_right_cancel h₂ : (i:ℝ) = j)
  let f := E ∘ Complex.ofReal ∘ a
  have hf : Injective f := E.injective.comp (Complex.ofReal_injective.comp hInj)
  have hFinite : (f ⁻¹' range fourPunctureFiniteMark).Finite := (finite_range _).preimage hf.injOn
  obtain ⟨n,hn⟩ := hFinite.exists_notMem
  have hP : f n ∈ fourPuncturePlane := by
    rw [←finite_marked_complement]
    exact hn
  refine ⟨⟨f n,hP⟩,?_⟩
  change if inside then ‖E.symm (E (a n : ℂ))‖ < 1 else 1 < ‖E.symm (E (a n : ℂ))‖
  rw [E.symm_apply_apply,Complex.norm_real]
  have h₂ : 1 < (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  cases inside
  · simp only [a,Bool.false_eq_true,ite_false,Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans h₂.le)]
    exact h₂
  · have hPos : 0 < ((n:ℝ)+2)⁻¹ := inv_pos.mpr (zero_lt_one.trans h₂)
    simp only [a,ite_true,Real.norm_eq_abs,abs_of_nonneg hPos.le]
    exact inv_lt_one_of_one_lt₀ h₂

/-- Read the bounded and unbounded Jordan regions as distinct actual
fine vertices of the literal same original four-ended chamber. -/
theorem original_marked_jordan_faces_are_two_actual_vertices
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) {W T : Set (OrbitSurface Δ)}
    (B : W ≃ₜ fourPuncturePlane) (E : ℂ ≃ₜ ℂ)
    (hTrace : ∀ p : W, p.val ∈ T ↔ ‖E.symm (B p).val‖ = 1)
    (a b : Components Δ F) (hNe : a ≠ b)
    (hParts : W \ T = componentImage Δ F a ∪ componentImage Δ F b) :
    ∃ u v : Components Δ F, u ≠ v ∧
      (∀ p : W, ‖E.symm (B p).val‖ < 1 → p.val ∈ componentImage Δ F u) ∧
      (∀ p : W, 1 < ‖E.symm (B p).val‖ → p.val ∈ componentImage Δ F v) ∧
      ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
  classical
  have hNotTrace (p : W) (h : ‖E.symm (B p).val‖ ≠ 1) : p.val ∈ W \ T :=
    ⟨p.property,fun hp => h ((hTrace p).mp hp)⟩
  have hAvoid (p : W) (h : ‖E.symm (B p).val‖ ≠ 1) : p.val ∈ complement Δ F := by
    have hp := hNotTrace p h
    rw [hParts] at hp
    rcases hp with hp | hp
    · exact ambient_image_subset Δ F _ hp
    · exact ambient_image_subset Δ F _ hp
  obtain ⟨p,hp⟩ := four_puncture_plane_meets_jordan_side E true
  obtain ⟨q,hq⟩ := four_puncture_plane_meets_jordan_side E false
  let p₀ := B.symm p
  let q₀ := B.symm q
  have hp₀ : ‖E.symm (B p₀).val‖ < 1 := by dsimp [p₀]; rwa [B.apply_symm_apply]
  have hq₀ : 1 < ‖E.symm (B q₀).val‖ := by dsimp [q₀]; rwa [B.apply_symm_apply]
  obtain ⟨u,hU⟩ := original_marked_jordan_side_in_one_fine_vertex Δ F B E true hAvoid p₀ hp₀
  obtain ⟨v,hV⟩ := original_marked_jordan_side_in_one_fine_vertex Δ F B E false hAvoid q₀ hq₀
  have hLabel (c : Components Δ F) (x : W) (h : ‖E.symm (B x).val‖ ≠ 1)
      (hx : x.val ∈ componentImage Δ F c) : c = a ∨ c = b := by
    have hX := hNotTrace x h
    rw [hParts] at hX
    rcases hX with hA | hB
    · exact Or.inl (not_ne_iff.mp (fun hNe => disjoint_left.mp (componentImages_disjoint Δ F hNe) hx hA))
    · exact Or.inr (not_ne_iff.mp (fun hNe => disjoint_left.mp (componentImages_disjoint Δ F hNe) hx hB))
  have hLabelsU := hLabel u p₀ hp₀.ne (hU p₀ hp₀)
  have hLabelsV := hLabel v q₀ hq₀.ne' (hV q₀ hq₀)
  have hDistinct : u ≠ v := by
    intro he
    let j := if u = a then b else a
    have hj : j ≠ u := by
      dsimp [j]
      split_ifs with h
      · rw [h]; exact hNe.symm
      · exact Ne.symm h
    let w := OrbitSurface.projection Δ (lift Δ F j)
    have hw : w ∈ componentImage Δ F j := ⟨_,mem_cutComponent Δ F _ (lift_mem Δ F j),rfl⟩
    have hwWT : w ∈ W \ T := by
      rw [hParts]
      by_cases h : u = a
      · exact Or.inr (by simpa [j,h] using hw)
      · exact Or.inl (by simpa [j,h] using hw)
    let w₀ : W := ⟨w,hwWT.1⟩
    have hwAvoid : ‖E.symm (B w₀).val‖ ≠ 1 := fun h => hwWT.2 ((hTrace w₀).mpr h)
    have hwSame : w ∈ componentImage Δ F u := by
      rcases lt_or_gt_of_ne hwAvoid with h | h
      · exact hU w₀ h
      · exact he.symm ▸ hV w₀ h
    exact disjoint_left.mp (componentImages_disjoint Δ F hj) hw hwSame
  refine ⟨u,v,hDistinct,hU,hV,?_⟩
  rcases hLabelsU with h | h <;> rcases hLabelsV with h' | h'
  · exact (hDistinct (h.trans h'.symm)).elim
  · exact Or.inl ⟨h,h'⟩
  · exact Or.inr ⟨h,h'⟩
  · exact (hDistinct (h.trans h'.symm)).elim

#print axioms original_marked_jordan_faces_are_two_actual_vertices

end WP.V5.BoundaryRelabelProposal
