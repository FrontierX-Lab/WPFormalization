import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.TriangleInteriorArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.CanonicalGraftAtlas.CodeAtlas

/-! A finite point on a genuine ideal side has a neighborhood covered
by the two exact developed closed triangle copies. -/
noncomputable section
open Set
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Brownian.BC.GraftDeterministic
open WP.V5.Brownian.BC.Geometry CyclicReroot OpeningHead SideDevelopment WP.V5.Local

private theorem triangleRegion_no_exterior (z : ℍ) :
    z ∈ triangleRegion ↔ ∀ j : Fin 3, z ∉ developedSideExterior j := by
  rw [triangleRegion_iff,Complex.normSq_apply,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
  constructor
  · intro h j hEx
    rw [developed_side_exterior_iff] at hEx
    fin_cases j <;> norm_num at hEx
    · exact not_lt_of_ge (by simpa only [pow_two] using h.2.2) hEx
    · exact not_lt_of_ge h.2.1 hEx
    · exact not_lt_of_ge h.1 hEx
  · intro h
    have h₀ := h 2
    have h₁ := h 1
    have h₂ := h 0
    simp only [developed_side_exterior_iff] at h₀ h₁ h₂
    norm_num at h₀ h₁ h₂
    exact ⟨h₀,h₁,by simpa only [pow_two] using h₂⟩

private theorem sidePoint_local_real_zero (j : Fin 3) (t : ℝ) :
    ((sideFrame j)⁻¹ • sidePoint j t).re = 0 := by
  rw [←sideFrame_smul j t,inv_smul_smul]
  simp [sidePoint]

private theorem sidePoint_of_local_real_zero (j : Fin 3) (z : ℍ)
    (h : ((sideFrame j)⁻¹ • z).re = 0) : ∃ t : ℝ, sidePoint j t = z := by
  let w := (sideFrame j)⁻¹ • z
  let t := -Real.log w.im
  have hw : sidePoint 2 t = w := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change 0 = ((sideFrame j)⁻¹ • z).re
      exact h.symm
    · simp [sidePoint,t,Real.exp_log w.im_pos]
  refine ⟨t,?_⟩
  rw [←sideFrame_smul j t,hw]
  exact smul_inv_smul _ _

theorem trianglePoint_interior_or_side (z : Triangle) :
    z.val ∈ developedTriangleInterior ∨ ∃ (j : Fin 3) (t : ℝ), sidePoint j t = z.val := by
  classical
  by_cases h : z.val ∈ developedTriangleInterior
  · exact Or.inl h
  change ¬ ∀ j : Fin 3, z.val ∈ developedSideInterior j at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hNeg := (triangleRegion_no_exterior z.val).mp z.property j
  change ¬ ((sideFrame j)⁻¹ • z.val).re < 0 at hNeg
  change ¬ 0 < ((sideFrame j)⁻¹ • z.val).re at hj
  obtain ⟨t,ht⟩ := sidePoint_of_local_real_zero j z.val
    (le_antisymm (le_of_not_gt hj) (le_of_not_gt hNeg))
  exact Or.inr ⟨j,t,ht⟩

private theorem sidePoint_strict_other (j k : Fin 3) (t : ℝ) (h : k ≠ j) :
    sidePoint j t ∈ developedSideInterior k := by
  let z := sidePoint j t
  change z ∈ _
  have hy := z.im_pos
  have hb := (triangleRegion_no_exterior z).mp (sidePoint_mem j t)
  have hSeam : ¬z ∈ developedSideInterior j := by
    change ¬0 < ((sideFrame j)⁻¹ • sidePoint j t).re
    rw [sidePoint_local_real_zero]
    exact lt_irrefl _
  fin_cases j <;> fin_cases k <;> norm_num at h
  all_goals rw [developedInterior_description]
  all_goals norm_num
  · have h0 := hb 0
    simp only [developed_side_exterior_iff] at h0
    rw [developedInterior_description] at hSeam
    norm_num at h0 hSeam
    have he : z.re ^ 2 + z.im ^ 2 = z.re := le_antisymm hSeam h0
    by_contra! hc
    have ha := mul_nonneg (by linarith only [hc] : 0 ≤ z.re) (sub_nonneg.mpr hc)
    nlinarith only [ha,he,sq_pos_of_pos hy]
  · have h0 := hb 0
    simp only [developed_side_exterior_iff] at h0
    rw [developedInterior_description] at hSeam
    norm_num at h0 hSeam
    nlinarith only [hSeam,sq_nonneg z.re,sq_pos_of_pos hy]
  · have he : z.re = 1 := by simp [z,sidePoint]
    nlinarith only [he,sq_pos_of_pos hy]
  · have he : z.re = 1 := by simp [z,sidePoint]
    rw [he]
    norm_num
  · have he : z.re = 0 := by simp [z,sidePoint]
    rw [he]
    positivity
  · have he : z.re = 0 := by simp [z,sidePoint]
    rw [he]
    norm_num

private def allOtherSides (j : Fin 3) : Set ℍ :=
  ⋂ k : {k : Fin 3 // k ≠ j}, developedSideInterior k.val

private theorem isOpen_allOtherSides (j : Fin 3) : IsOpen (allOtherSides j) :=
  isOpen_iInter_of_finite (fun _ => isOpen_lt continuous_const (by fun_prop))

private theorem sidePoint_mem_allOtherSides (j : Fin 3) (t : ℝ) :
    sidePoint j t ∈ allOtherSides j :=
  mem_iInter.mpr (fun k => sidePoint_strict_other j k.val t k.property)

/-- Every finite point of the closed model triangle is a limit of
points in its actual open interior. -/
theorem triangleRegion_subset_closure_developedInterior :
    triangleRegion ⊆ closure developedTriangleInterior := by
  intro z hz
  rcases trianglePoint_interior_or_side (⟨z,hz⟩ : Triangle) with h | ⟨j,t,he⟩
  · exact subset_closure h
  · change sidePoint j t = z at he
    subst z
    let w := (sideFrame j)⁻¹ • sidePoint j t
    let p (x : ℝ) : ℍ := ⟨⟨x,w.im⟩,w.im_pos⟩
    let F (x : ℝ) := sideFrame j • p x
    have hp : Continuous p := by
      apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      change Continuous (fun x : ℝ => (⟨x,w.im⟩ : ℂ))
      have hc : Continuous (fun x : ℝ => (x : ℂ) + (w.im : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      convert hc using 1
      funext x
      apply Complex.ext <;> simp
    have hF : Continuous F := (continuous_const_smul _).comp hp
    have h0 : F 0 = sidePoint j t := by
      have he : p 0 = w := by
        apply UpperHalfPlane.ext
        apply Complex.ext
        · change 0 = ((sideFrame j)⁻¹ • sidePoint j t).re
          exact (sidePoint_local_real_zero j t).symm
        · rfl
      change sideFrame j • p 0 = _
      rw [he]
      exact smul_inv_smul _ _
    apply mem_closure_iff.mpr
    intro V hV hzV
    have hn : F ⁻¹' (V ∩ allOtherSides j) ∈ 𝓝 (0 : ℝ) :=
      ((hV.inter (isOpen_allOtherSides j)).preimage hF).mem_nhds
        (by rw [mem_preimage,h0]; exact ⟨hzV,sidePoint_mem_allOtherSides j t⟩)
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hn
    have hi : r/2 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)]
      linarith
    have hV' := hBall hi
    refine ⟨F (r/2),hV'.1,?_⟩
    intro k
    by_cases he : k = j
    · subst k
      change 0 < ((sideFrame j)⁻¹ • (sideFrame j • p (r/2))).re
      rw [inv_smul_smul]
      exact half_pos hr
    · exact mem_iInter.mp hV'.2 ⟨k,he⟩

private theorem mem_triangleRegion_of_otherSides {j : Fin 3} {z : ℍ}
    (h : z ∈ allOtherSides j) (hj : z ∉ developedSideExterior j) : z ∈ triangleRegion := by
  apply (triangleRegion_no_exterior z).mpr
  intro k hk
  by_cases he : k = j
  · subst k
    exact hj hk
  · have hi : z ∈ developedSideInterior k := mem_iInter.mp h ⟨k,he⟩
    change 0 < ((sideFrame k)⁻¹ • z).re at hi
    change ((sideFrame k)⁻¹ • z).re < 0 at hk
    exact (not_lt_of_ge hi.le) hk

private theorem twoTriangle_sideNeighborhood (j k : Fin 3) (t s : ℝ) (A : PSL2)
    (hSide : A • sidePoint k s = sidePoint j t)
    (hSideExterior : ∀ w : ℍ, A • w ∈ developedSideExterior j → w ∈ developedSideInterior k) :
    ∃ U : Set ℍ, IsOpen U ∧ sidePoint j t ∈ U ∧
      U ⊆ triangleRegion ∪ (fun x : ℍ => A • x) '' triangleRegion := by
  let U := allOtherSides j ∩ (fun x : ℍ => A⁻¹ • x) ⁻¹' allOtherSides k
  have hU : IsOpen U := (isOpen_allOtherSides j).inter
    ((isOpen_allOtherSides k).preimage (continuous_const_smul A⁻¹))
  have hUK : A⁻¹ • sidePoint j t ∈ allOtherSides k := by
    rw [←hSide,inv_smul_smul]
    exact sidePoint_mem_allOtherSides k s
  refine ⟨U,hU,⟨sidePoint_mem_allOtherSides j t,hUK⟩,?_⟩
  intro x hx
  by_cases hEx : x ∈ developedSideExterior j
  · right
    let w := A⁻¹ • x
    have hw : A • w = x := smul_inv_smul _ _
    have hi : w ∈ developedSideInterior k := hSideExterior w (hw.symm ▸ hEx)
    have hn : w ∉ developedSideExterior k := by
      change 0 < ((sideFrame k)⁻¹ • w).re at hi
      exact not_lt_of_ge hi.le
    exact ⟨w,mem_triangleRegion_of_otherSides hx.2 hn,hw⟩
  · exact Or.inl (mem_triangleRegion_of_otherSides hx.1 hEx)

theorem actual_developed_seam_neighborhood (j k : Fin 3) (c t : ℝ) :
    ∃ U : Set ℍ, IsOpen U ∧ sidePoint j t ∈ U ∧
      U ⊆ triangleRegion ∪ (fun x : ℍ => developingStep j k c • x) '' triangleRegion :=
  twoTriangle_sideNeighborhood j k t (c-t) (developingStep j k c)
    (CanonicalGraftAtlas.developingStep_smul j k c t)
    (fun w => (developed_step_crosses_side j k c w).mp)

private theorem leafTranslation_complex (z : ℍ) :
    ((leafTranslation • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
  rw [leafTranslation,WP.V5.Local.Representation.mk_smul,UpperHalfPlane.coe_specialLinearGroup_apply]
  norm_num [leafTranslationSL]

private theorem leafTranslation_re (z : ℍ) : (leafTranslation • z).re = z.re + 1 := by
  simpa only [Complex.add_re,Complex.one_re,UpperHalfPlane.coe_re] using
    congrArg Complex.re (leafTranslation_complex z)

theorem leafTranslation_seam (t : ℝ) :
    leafTranslation • sidePoint 2 (-t) = sidePoint 1 t := by
  apply UpperHalfPlane.ext
  rw [leafTranslation_complex]
  simp [sidePoint,Complex.ext_iff]

theorem actual_developed_fold_neighborhood_right (t : ℝ) :
    ∃ U : Set ℍ, IsOpen U ∧ sidePoint 1 t ∈ U ∧
      U ⊆ triangleRegion ∪ (fun x : ℍ => leafTranslation • x) '' triangleRegion := by
  apply twoTriangle_sideNeighborhood 1 2 t (-t) leafTranslation (leafTranslation_seam t)
  intro w hw
  rw [developed_side_exterior_iff] at hw
  rw [developedInterior_description]
  norm_num at hw ⊢
  change 1 < (leafTranslation • w).re at hw
  rw [leafTranslation_re] at hw
  linarith only [hw]

theorem actual_developed_fold_neighborhood_left (t : ℝ) :
    ∃ U : Set ℍ, IsOpen U ∧ sidePoint 2 t ∈ U ∧
      U ⊆ triangleRegion ∪ (fun x : ℍ => leafTranslation⁻¹ • x) '' triangleRegion := by
  have h : leafTranslation⁻¹ • sidePoint 1 (-t) = sidePoint 2 t := by
    rw [←leafTranslation_seam (-t),inv_smul_smul,neg_neg]
  apply twoTriangle_sideNeighborhood 2 1 t (-t) leafTranslation⁻¹ h
  intro w hw
  rw [developed_side_exterior_iff] at hw
  rw [developedInterior_description]
  norm_num at hw ⊢
  have he := leafTranslation_re (leafTranslation⁻¹ • w)
  rw [smul_inv_smul] at he
  change (leafTranslation⁻¹ • w).re < 0 at hw
  linarith only [hw,he]

end WP.V5.Brownian.BC.GraftDeterministic
