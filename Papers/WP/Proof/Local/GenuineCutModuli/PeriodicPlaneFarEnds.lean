import Papers.WP.Proof.Local.GenuineCutModuli.PlaneCuffOrientation
import Papers.WP.Proof.Geometry.ActualFiniteCutKleinConvexity
import Mathlib.Algebra.Field.Periodic

/-! Transverse ends for a planar homeomorphism equivariant under vertical translations. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Function Topology
open scoped unitInterval

namespace WP.Topology.FreePuncturedWinding

open WP.Geometry.HyperbolicModel.FiniteCut (same_strict_sign)

/-- Translation by the longitudinal coordinate, keeping the transverse coordinate. -/
def planeVerticalTranslation (t : ℝ) (z : ℂ) : ℂ := ⟨z.re,z.im+t⟩

/-- A continuous vertically periodic function is bounded on every closed finite strip. -/
theorem abs_le_on_plane_periodic_strip (f : ℂ → ℝ) (hf : Continuous f)
    (L : ℝ) (hL : 0 < L) (hP : ∀ x : ℝ, Periodic (fun y : ℝ => f ⟨x,y⟩) L)
    (a b : ℝ) : ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Icc a b → |f z| ≤ C := by
  let g : ℝ × ℝ → ℝ := fun p => |f (Complex.equivRealProdCLM.symm p)|
  have hg : Continuous g := (hf.comp Complex.equivRealProdCLM.symm.continuous).abs
  obtain ⟨C,hC⟩ := ((isCompact_Icc.prod (isCompact_Icc (a := 0) (b := L))).image hg).bddAbove
  refine ⟨C,fun z hz => ?_⟩
  obtain ⟨y,hy,he⟩ := (hP z.re).exists_mem_Ico₀ hL z.im
  have hz' : (⟨z.re,z.im⟩ : ℂ) = z := Complex.ext rfl rfl
  change f ⟨z.re,z.im⟩ = f ⟨z.re,y⟩ at he
  rw [hz'] at he
  rw [he]
  exact hC (mem_image_of_mem g (show (z.re,y) ∈ Icc a b ×ˢ Icc 0 L from
    ⟨hz,Ico_subset_Icc_self hy⟩))

theorem far_ends_have_one_sign (H : ℂ ≃ₜ ℂ) (L B : ℝ)
    (hL : 0 < L) (hB : B ≠ 0)
    (hP : ∀ z, H (planeVerticalTranslation L z) = planeVerticalTranslation B (H z)) :
    ∃ R : ℝ, 0 < R ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ z : ℂ, R < |z.re| → 0 < (ε*z.re)*(H z).re := by
  have hInv (z : ℂ) : H.symm (planeVerticalTranslation B z) =
      planeVerticalTranslation L (H.symm z) := by
    apply H.injective
    rw [hP,H.apply_symm_apply,H.apply_symm_apply]
  have hInvP (x : ℝ) : Periodic (fun y : ℝ => (H.symm ⟨x,y⟩).re) |B| := by
    have hp : Periodic (fun y : ℝ => (H.symm ⟨x,y⟩).re) B := by
      intro y
      have h := congrArg Complex.re (hInv ⟨x,y⟩)
      exact h
    by_cases hb : 0 ≤ B
    · simpa only [abs_of_nonneg hb] using hp
    · simpa only [abs_of_neg (lt_of_not_ge hb)] using hp.neg
  obtain ⟨C,hC⟩ := abs_le_on_plane_periodic_strip (fun z => (H.symm z).re)
    (Complex.continuous_re.comp H.symm.continuous) |B| (abs_pos.mpr hB) hInvP 0 0
  let R := max 1 C
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hOff (z : ℂ) (hz : R < |z.re|) : (H z).re ≠ 0 := by
    intro he
    have hv := hC (H z) (by simp only [he,mem_Icc,le_refl,and_self])
    rw [H.symm_apply_apply] at hv
    exact (lt_of_lt_of_le hz hv).not_ge (le_max_right _ _)
  have hForward (x : ℝ) : Periodic (fun y : ℝ => (H ⟨x,y⟩).re) L := by
    intro y
    have h := congrArg Complex.re (hP ⟨x,y⟩)
    exact h
  obtain ⟨D,hD⟩ := abs_le_on_plane_periodic_strip (fun z => (H z).re)
    (Complex.continuous_re.comp H.continuous) L hL hForward (-R) R
  let p : ℂ := ⟨R+1,0⟩
  let q : ℂ := ⟨-R-1,0⟩
  let Spos : Set ℂ := {z | R < z.re}
  let Sneg : Set ℂ := {z | z.re < -R}
  have hp : p ∈ Spos := by change R < R+1; linarith only
  have hq : q ∈ Sneg := by change -R-1 < -R; linarith only
  have hpc : IsPreconnected Spos := (convex_halfSpace_gt Complex.reCLM.isLinear R).isPreconnected
  have hqc : IsPreconnected Sneg := (convex_halfSpace_lt Complex.reCLM.isLinear (-R)).isPreconnected
  have hCon := Complex.continuous_re.comp H.continuous
  have hPside (z : ℂ) (hz : z ∈ Spos) :
      (0 < (H p).re ∧ 0 < (H z).re) ∨ ((H p).re < 0 ∧ (H z).re < 0) := by
    apply same_strict_sign hpc _ hCon.continuousOn (fun w hw => hOff w ?_) p z hp hz
    exact lt_of_lt_of_le hw (le_abs_self _)
  have hQside (z : ℂ) (hz : z ∈ Sneg) :
      (0 < (H q).re ∧ 0 < (H z).re) ∨ ((H q).re < 0 ∧ (H z).re < 0) := by
    apply same_strict_sign hqc _ hCon.continuousOn (fun w hw => hOff w ?_) q z hq hz
    change w.re < -R at hw
    exact lt_of_lt_of_le (by linarith only [hw] : R < -w.re) (neg_le_abs _)
  have hSurjFar (x : ℝ) (hx : D < |x|) : ∃ z : ℂ, R < |z.re| ∧ (H z).re = x := by
    refine ⟨H.symm ⟨x,0⟩,?_,congrArg Complex.re (H.apply_symm_apply ⟨x,0⟩)⟩
    by_contra! hn
    have hw : (H.symm ⟨x,0⟩).re ∈ Icc (-R) R := abs_le.mp hn
    have hh := hD (H.symm ⟨x,0⟩) hw
    rw [H.apply_symm_apply] at hh
    exact (not_lt_of_ge hh) hx
  have hAt (x : ℝ) (hx : D < |x|) :
      ((0 < (H p).re ∧ 0 < x) ∨ ((H p).re < 0 ∧ x < 0)) ∨
      ((0 < (H q).re ∧ 0 < x) ∨ ((H q).re < 0 ∧ x < 0)) := by
    obtain ⟨z,hz,he⟩ := hSurjFar x hx
    rw [← he]
    rw [lt_abs] at hz
    exact hz.elim (fun ht => Or.inl (hPside z ht))
      (fun ht => Or.inr (hQside z (by dsimp [Sneg]; linarith only [ht])))
  let K := |D|+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hKD : D < K := by dsimp [K]; linarith only [le_abs_self D]
  have hPlus := hAt K (by simpa only [abs_of_pos hK] using hKD)
  have hMinus := hAt (-K) (by simpa only [abs_neg,abs_of_pos hK] using hKD)
  have hEither : (0 < (H p).re ∧ (H q).re < 0) ∨ ((H p).re < 0 ∧ 0 < (H q).re) := by
    rcases hPlus with (⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨_, h⟩)
    · rcases hMinus with (⟨_,h'⟩ | ⟨h',_⟩) | (⟨_,h'⟩ | ⟨h',_⟩)
      · linarith only [hK,h']
      · linarith only [h,h']
      · linarith only [hK,h']
      · exact Or.inl ⟨h,h'⟩
    · linarith only [hK,h]
    · rcases hMinus with (⟨_,h'⟩ | ⟨h',_⟩) | (⟨_,h'⟩ | ⟨h',_⟩)
      · linarith only [hK,h']
      · exact Or.inr ⟨h',h⟩
      · linarith only [hK,h']
      · linarith only [h,h']
    · linarith only [hK,h]
  refine ⟨R,hR,?_⟩
  rcases hEither with ⟨hp',hq'⟩ | ⟨hp',hq'⟩
  · refine ⟨1,Or.inl rfl,fun z hz => ?_⟩
    rw [lt_abs] at hz
    rcases hz with hpz | hn
    · have hpz' := ((hPside z hpz).resolve_right (fun h => hp'.not_gt h.1)).2
      simpa only [one_mul] using mul_pos (hR.trans hpz) hpz'
    · have hneg : z ∈ Sneg := by dsimp [Sneg]; linarith only [hn]
      have hn' := ((hQside z hneg).resolve_left (fun h => hq'.not_gt h.1)).2
      simpa only [one_mul] using mul_pos_of_neg_of_neg (by linarith only [hn,hR] : z.re < 0) hn'
  · refine ⟨-1,Or.inr rfl,fun z hz => ?_⟩
    rw [lt_abs] at hz
    rcases hz with hpz | hn
    · have hpz' := ((hPside z hpz).resolve_left (fun h => hp'.not_gt h.1)).2
      rw [neg_one_mul]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hR.trans hpz)) hpz'
    · have hneg : z ∈ Sneg := by dsimp [Sneg]; linarith only [hn]
      have hn' := ((hQside z hneg).resolve_right (fun h => hq'.not_gt h.1)).2
      rw [neg_one_mul]
      exact mul_pos (by linarith only [hn,hR]) hn'

end WP.Topology.FreePuncturedWinding
