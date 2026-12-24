import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.OrbitBallDisks
import Mathlib.Topology.Order.Lattice

/-! A genuine simultaneous half-plane chart for the contacting disk union. -/

noncomputable section

open Set Metric Topology

namespace WP.V5.Stage1.FGCore

private theorem complex_sqDist_eq_sum (x c : ℂ) :
    dist x c ^ 2 = (x.re - c.re)^2 + (x.im - c.im)^2 := by
  rw [Complex.dist_eq, ←Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  ring

private def graphShiftHomeomorph (f : ℝ → ℝ) (hf : Continuous f) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re,z.im - f z.re⟩
  invFun z := ⟨z.re,z.im + f z.re⟩
  left_inv z := Complex.ext rfl (by dsimp; ring)
  right_inv z := Complex.ext rfl (by dsimp; ring)
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk (Complex.continuous_im.sub (hf.comp Complex.continuous_re)))
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk (Complex.continuous_im.add (hf.comp Complex.continuous_re)))

/-- When the given boundary point is zero and the common inward point
is (i), each closed disk has a local lower graph. Their finite union
is locally the epigraph of the actual pointwise minimum. -/
private theorem normalized_disk_union_halfplane {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (c : ι → ℂ) (r : ι → ℝ)
    (h0 : ∀ i ∈ F, dist (0 : ℂ) (c i) = r i)
    (hI : ∀ i ∈ F, dist Complex.I (c i) < r i) :
    ∃ (W : Set ℂ) (H : ℂ ≃ₜ ℂ), IsOpen W ∧ (0 : ℂ) ∈ W ∧ H 0 = 0 ∧
      ∀ w ∈ W, (∃ i ∈ F, w ∈ closedBall (c i) (r i)) ↔ 0 ≤ (H w).im := by
  have hC (i : ι) (hi : i ∈ F) : 0 < (c i).im := by
    have hR : 0 ≤ r i := dist_nonneg.trans_eq (h0 i hi)
    have hEq := congrArg (fun s : ℝ => s ^ 2) (h0 i hi)
    have hh := (sq_lt_sq₀ dist_nonneg hR).mpr (hI i hi)
    rw [complex_sqDist_eq_sum] at hEq hh
    simp only [Complex.zero_re,Complex.zero_im,Complex.I_re,Complex.I_im,zero_sub,
      neg_sq] at hEq hh
    nlinarith only [hEq,hh]
  let d (i : ι) (u : ℝ) := (r i)^2 - (u - (c i).re)^2
  let lo (i : ι) (u : ℝ) := (c i).im - Real.sqrt (d i u)
  let hi (i : ι) (u : ℝ) := (c i).im + Real.sqrt (d i u)
  have hd (i : ι) : Continuous (d i) := by dsimp [d]; fun_prop
  have hlo (i : ι) : Continuous (lo i) := continuous_const.sub (Real.continuous_sqrt.comp (hd i))
  have hhi (i : ι) : Continuous (hi i) := continuous_const.add (Real.continuous_sqrt.comp (hd i))
  have hD0 (i : ι) (hm : i ∈ F) : d i 0 = ((c i).im)^2 := by
    have hEq := congrArg (fun s : ℝ => s ^ 2) (h0 i hm)
    rw [complex_sqDist_eq_sum] at hEq
    dsimp [d]
    simp only [Complex.zero_re, Complex.zero_im,zero_sub,neg_sq] at hEq ⊢
    linarith
  have hlo0 (i : ι) (hm : i ∈ F) : lo i 0 = 0 := by
    dsimp [lo]
    rw [hD0 i hm,Real.sqrt_sq (hC i hm).le,sub_self]
  let W := ⋂ i ∈ F, {w : ℂ | 0 < d i w.re ∧ w.im < hi i w.re}
  let f (u : ℝ) := F.inf' hF (fun i => lo i u)
  let H := graphShiftHomeomorph f (Continuous.finset_inf'_apply hF fun i _ => hlo i)
  have hW : IsOpen W := isOpen_biInter_finset fun i _ =>
    (isOpen_lt continuous_const ((hd i).comp Complex.continuous_re)).inter
      (isOpen_lt Complex.continuous_im ((hhi i).comp Complex.continuous_re))
  have hW0 : (0 : ℂ) ∈ W := by
    apply mem_iInter₂.mpr
    intro i hm
    change 0 < d i 0 ∧ 0 < hi i 0
    have h := hC i hm
    rw [hD0 i hm]
    exact ⟨sq_pos_of_pos h,add_pos_of_pos_of_nonneg h (Real.sqrt_nonneg _)⟩
  have hf0 : f 0 = 0 := by
    apply le_antisymm
    · let i := hF.choose
      have hm : i ∈ F := hF.choose_spec
      exact (Finset.inf'_le_iff hF).mpr ⟨i,hm,(hlo0 i hm).le⟩
    · exact Finset.le_inf' hF _ fun i hm => (hlo0 i hm).ge
  have hDisk (w : ℂ) (hw : w ∈ W) (i : ι) (hm : i ∈ F) :
      w ∈ closedBall (c i) (r i) ↔ lo i w.re ≤ w.im := by
    have hw' := mem_iInter₂.mp hw i hm
    have hR : 0 ≤ r i := dist_nonneg.trans_eq (h0 i hm)
    have hD : 0 < d i w.re := hw'.1
    have hSq := Real.sq_sqrt hD.le
    have hS := Real.sqrt_nonneg (d i w.re)
    rw [mem_closedBall,←sq_le_sq₀ dist_nonneg hR,complex_sqDist_eq_sum]
    have hQ : (w.re - (c i).re)^2 + (w.im - (c i).im)^2 ≤ (r i)^2 ↔
        (w.im - (c i).im)^2 ≤ (Real.sqrt (d i w.re))^2 := by
      rw [hSq]
      dsimp [d]
      exact ⟨fun h => by linarith only [h],fun h => by linarith only [h]⟩
    rw [hQ,←sq_abs (w.im - (c i).im),sq_le_sq₀ (abs_nonneg _) hS,abs_le]
    change _ ∧ _ ↔ (c i).im - Real.sqrt (d i w.re) ≤ w.im
    have hu := hw'.2
    dsimp [hi] at hu
    constructor
    · intro hh
      linarith [hh.1]
    · intro hh
      exact ⟨by linarith,by linarith⟩
  refine ⟨W,H,hW,hW0,Complex.ext rfl (by change 0 - f 0 = 0; rw [hf0,sub_zero]),?_⟩
  intro w hw
  change (∃ i ∈ F, w ∈ closedBall (c i) (r i)) ↔ 0 ≤ w.im - f w.re
  rw [sub_nonneg,Finset.inf'_le_iff]
  exact ⟨fun ⟨i,hm,hi⟩ => ⟨i,hm,(hDisk w hw i hm).mp hi⟩,
    fun ⟨i,hm,hi⟩ => ⟨i,hm,(hDisk w hw i hm).mpr hi⟩⟩

/-- A point where finitely many actual closed Euclidean disks meet has a
local half-plane chart for their union if they share a strict interior point. -/
theorem disk_union_has_halfplane_chart {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (c : ι → ℂ) (r : ι → ℝ) (x q : ℂ)
    (hx : ∀ i ∈ F, dist x (c i) = r i)
    (hq : ∀ i ∈ F, dist q (c i) < r i) :
    ∃ (W : Set ℂ) (H : ℂ ≃ₜ ℂ), IsOpen W ∧ x ∈ W ∧ H x = 0 ∧
      ∀ w ∈ W, (∃ i ∈ F, w ∈ closedBall (c i) (r i)) ↔ 0 ≤ (H w).im := by
  have hqx : q ≠ x := by
    intro he
    obtain ⟨i,hm⟩ := hF
    exact (hq i hm).ne (he ▸ hx i hm)
  let k := Complex.I / (q - x)
  have hk : k ≠ 0 := div_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hqx)
  let L := (Homeomorph.addLeft (-x)).trans (Homeomorph.mulLeft₀ k hk)
  have hL (z : ℂ) : L z = k * (z - x) := by
    change k * (-x + z) = _
    rw [add_comm,sub_eq_add_neg]
  have hLx : L x = 0 := by rw [hL,sub_self,mul_zero]
  have hLq : L q = Complex.I := by rw [hL]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr hqx)
  have hScale (a b : ℂ) : dist (L a) (L b) = ‖k‖ * dist a b := by
    rw [hL,hL,Complex.dist_eq,Complex.dist_eq,←mul_sub,sub_sub_sub_cancel_right,norm_mul]
  let C (i : ι) := L (c i)
  let R (i : ι) := ‖k‖ * r i
  have h0 (i : ι) (hi : i ∈ F) : dist (0 : ℂ) (C i) = R i := by
    rw [←hLx,show C i = L (c i) from rfl,hScale,hx i hi]
  have hI (i : ι) (hi : i ∈ F) : dist Complex.I (C i) < R i := by
    rw [←hLq,show C i = L (c i) from rfl,hScale]
    exact mul_lt_mul_of_pos_left (hq i hi) (norm_pos_iff.mpr hk)
  obtain ⟨W,H,hW,hW0,hH0,hModel⟩ := normalized_disk_union_halfplane F hF C R h0 hI
  refine ⟨L ⁻¹' W,L.trans H,hW.preimage L.continuous,?_,?_,?_⟩
  · change L x ∈ W
    rwa [hLx]
  · change H (L x) = 0
    rwa [hLx]
  · intro w hw
    have hDisk (i : ι) : w ∈ closedBall (c i) (r i) ↔ L w ∈ closedBall (C i) (R i) := by
      rw [mem_closedBall,mem_closedBall,show C i = L (c i) from rfl,hScale]
      exact (mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr hk)).symm
    exact (exists_congr fun i => and_congr_right fun _ => hDisk i).trans (hModel (L w) hw)

end WP.V5.Stage1.FGCore
