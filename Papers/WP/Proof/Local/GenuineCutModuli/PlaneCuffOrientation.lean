import Papers.WP.Proof.Topology.Clutching.FreePuncturedWinding

/-! An oriented plane homeomorphism has the same sign along a cuff as
across it, in the two oriented coordinate charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 370000

open Set Function _root_.Topology
open scoped unitInterval

namespace WP.Topology.FreePuncturedWinding

open WP.External.ShortLoopStraighteningGeometry WP.ComplexPhaseHomotopy WP.CircleLift

private def scaledTurnLoop (a : ℂ) (ha : a ≠ 0) (n : ℤ) : ClosedLoop PuncturedComplex :=
  ⟨⟨fun t => ⟨a * (turnLoop n t : ℂ),mul_ne_zero ha (turnLoop n t).coe_ne_zero⟩,
    (continuous_const.mul (continuous_subtype_val.comp (turnLoop n).continuous)).subtype_mk _⟩,
    Subtype.ext (by
      change a * (turnLoop n 0 : ℂ) = a * (turnLoop n 1 : ℂ)
      rw [(turnLoop n).source,(turnLoop n).target])⟩

private theorem scaledTurnLoop_winding (a : ℂ) (ha : a ≠ 0) (n : ℤ) :
    closedWinding (scaledTurnLoop a ha n) = n := by
  have h : phaseAtOne (scaledTurnLoop a ha n) = turnLoop n := by
    apply Path.ext
    funext t
    change phase (a * (turnLoop n t : ℂ)) (mul_ne_zero ha (turnLoop n t).coe_ne_zero) /
      phase (a * (turnLoop n 0 : ℂ)) (mul_ne_zero ha (turnLoop n 0).coe_ne_zero) = _
    rw [phase_mul _ _ ha (turnLoop n t).coe_ne_zero,
      phase_mul _ _ ha (turnLoop n 0).coe_ne_zero,phase_of_circle,phase_of_circle,
      (turnLoop n).source,mul_one,mul_div_cancel_left]
  rw [closedWinding,h,winding_turnLoop]

private theorem weighted_sameSign_ne_zero (t : unitInterval) (a b : ℝ) (h : 0 < a * b) :
    (1-t.val) * a + t.val * b ≠ 0 := by
  rcases eq_or_lt_of_le t.property.1 with he | ht
  · simpa only [← he,sub_zero,one_mul,zero_mul,add_zero] using
      (fun he' : a = 0 => by rw [he',zero_mul] at h; exact (lt_irrefl 0) h)
  rcases mul_pos_iff.mp h with h' | h'
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) h'.1.le)
      (mul_pos ht h'.2)).ne'
  · exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr t.property.2) h'.1.le) (mul_neg_of_pos_of_neg ht h'.2)).ne

/-- On the unit circle each point can use either coordinate to compare
its image with the signed coordinate reflection. An oriented plane
homeomorphism cannot have the two opposite reflection signs. -/
theorem plane_coordinate_signs_eq_of_circle
    (H : ℂ ≃ₜ ℂ) (h₀ : H 0 = 0)
    (I₀ : unitInterval → ℂ ≃ₜ ℂ)
    (hI : Continuous fun p : unitInterval × ℂ => I₀ p.1 p.2)
    (hStart : I₀ 0 = Homeomorph.refl ℂ) (hEnd : I₀ 1 = H)
    (εx εy : ℝ) (hx : εx = 1 ∨ εx = -1) (hy : εy = 1 ∨ εy = -1)
    (hCircle : ∀ z : Circle,
      0 < (εx * (z : ℂ).re) * (H z).re ∨ 0 < (εy * (z : ℂ).im) * (H z).im) :
    εx = εy := by
  by_contra hn
  have he : εy = -εx := by
    rcases hx with h | h <;> rcases hy with h' | h'
    · exact (hn (h.trans h'.symm)).elim
    · simp [h,h']
    · simp [h,h']
    · exact (hn (h.trans h'.symm)).elim
  have he0 : (εx : ℂ) ≠ 0 := by rcases hx with h | h <;> simp [h]
  let u (t : unitInterval) := (turnLoop 1 t : ℂ)
  have hu : Continuous u := continuous_subtype_val.comp (turnLoop 1).continuous
  have hu0 (t : unitInterval) : u t ≠ 0 := (turnLoop 1 t).coe_ne_zero
  have huClose : u 0 = u 1 := by dsimp [u]; rw [(turnLoop 1).source,(turnLoop 1).target]
  let hLoop : ClosedLoop PuncturedComplex :=
    ⟨⟨fun t => ⟨H (u t),fun h => hu0 t (H.injective (h.trans h₀.symm))⟩,
      (H.continuous.comp hu).subtype_mk _⟩,Subtype.ext (congrArg H huClose)⟩
  let v (p : unitInterval × unitInterval) := I₀ p.1 (u p.2) - I₀ p.1 0
  have hv (p : unitInterval × unitInterval) : v p ≠ 0 :=
    fun h => hu0 _ ((I₀ p.1).injective (sub_eq_zero.mp h))
  have hvCont : Continuous v :=
    (hI.comp (continuous_fst.prodMk (hu.comp continuous_snd))).sub
      (hI.comp (continuous_fst.prodMk continuous_const))
  have hvHom : (scaledTurnLoop 1 one_ne_zero 1).FreelyHomotopic hLoop := by
    refine ⟨{
      toFun := fun p => ⟨v p,hv p⟩
      continuous_toFun := hvCont.subtype_mk _
      map_zero_left := fun t => Subtype.ext ?_
      map_one_left := fun t => Subtype.ext ?_
      prop' := fun t => Subtype.ext ?_ }⟩
    · change I₀ 0 (u t) - I₀ 0 0 = 1 * u t
      simp [hStart]
    · change I₀ 1 (u t) - I₀ 1 0 = H (u t)
      rw [hEnd,h₀,sub_zero]
    · change I₀ t (u 0) - I₀ t 0 = I₀ t (u 1) - I₀ t 0
      rw [huClose]
  let g (t : unitInterval) := (εx : ℂ) * (turnLoop (-1) t : ℂ)
  have hg (t : unitInterval) : g t = (εx : ℂ) * star (u t) := by
    change (εx : ℂ) * (turnLoop (-1) t : ℂ) = _
    rw [turnLoop_inverse 1,Circle.coe_inv_eq_conj]
    rfl
  have hgRe (t : unitInterval) : (g t).re = εx * (u t).re := by
    rw [hg]
    simp [Complex.mul_re]
  have hgIm (t : unitInterval) : (g t).im = εy * (u t).im := by
    rw [hg,he]
    simp [Complex.mul_im,mul_neg,neg_mul]
  let w (p : unitInterval × unitInterval) :=
    (1 - p.1.val) • H (u p.2) + p.1.val • g p.2
  have hw (p : unitInterval × unitInterval) : w p ≠ 0 := by
    intro h
    rcases hCircle (turnLoop 1 p.2) with hRe | hIm
    · have hr := congrArg Complex.re h
      simp [w,Complex.real_smul,Complex.add_re,Complex.mul_re] at hr
      exact weighted_sameSign_ne_zero p.1 _ _ (by
        rw [hgRe,mul_comm]
        exact hRe) hr
    · have hi := congrArg Complex.im h
      simp [w,Complex.real_smul,Complex.add_im,Complex.mul_im] at hi
      exact weighted_sameSign_ne_zero p.1 _ _ (by
        rw [hgIm,mul_comm]
        exact hIm) hi
  have hgCont : Continuous g :=
    continuous_const.mul (continuous_subtype_val.comp (turnLoop (-1)).continuous)
  have hwCont : Continuous w :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (H.continuous.comp (hu.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul (hgCont.comp continuous_snd))
  have hwHom : hLoop.FreelyHomotopic (scaledTurnLoop εx he0 (-1)) := by
    refine ⟨{
      toFun := fun p => ⟨w p,hw p⟩
      continuous_toFun := hwCont.subtype_mk _
      map_zero_left := fun t => Subtype.ext ?_
      map_one_left := fun t => Subtype.ext ?_
      prop' := fun t => Subtype.ext ?_ }⟩
    · change (1-(0 : unitInterval).val) • H (u t) + (0 : unitInterval).val • g t = H (u t)
      simp
    · change (1-(1 : unitInterval).val) • H (u t) + (1 : unitInterval).val • g t = g t
      simp
    · change (1-t.val) • H (u 0) + t.val • g 0 = (1-t.val) • H (u 1) + t.val • g 1
      rw [huClose,hg 0,hg 1,huClose]
  have hW := (closedWinding_eq_of_freelyHomotopic hvHom).trans (closedWinding_eq_of_freelyHomotopic hwHom)
  rw [scaledTurnLoop_winding,scaledTurnLoop_winding] at hW
  norm_num at hW

/-- A homeomorphism isotopic to the identity cannot have different signs
along the vertical marked axis and across it. The isotopy need not fix
the crossing point during intermediate times. -/
theorem plane_cuff_axis_sign_eq_of_isotopy
    (H : ℂ ≃ₜ ℂ) (h₀ : H 0 = 0)
    (I₀ : unitInterval → ℂ ≃ₜ ℂ)
    (hI : Continuous fun p : unitInterval × ℂ => I₀ p.1 p.2)
    (hStart : I₀ 0 = Homeomorph.refl ℂ) (hEnd : I₀ 1 = H)
    (εx εy : ℝ) (hx : εx = 1 ∨ εx = -1) (hy : εy = 1 ∨ εy = -1)
    (hRe : ∀ z : ℂ, z.re ≠ 0 → 0 < (εx * z.re) * (H z).re)
    (hIm : ∀ z : ℂ, z.re = 0 → z.im ≠ 0 → 0 < (εy * z.im) * (H z).im) :
    εx = εy := by
  apply plane_coordinate_signs_eq_of_circle H h₀ I₀ hI hStart hEnd εx εy hx hy
  intro z
  by_cases hzero : (z : ℂ).re = 0
  · exact Or.inr (hIm z hzero (fun hIm => z.coe_ne_zero (Complex.ext hzero hIm)))
  · exact Or.inl (hRe z hzero)

end WP.Topology.FreePuncturedWinding
