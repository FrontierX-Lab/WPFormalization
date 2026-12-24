import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-! A finite labelled partition in a plane chart is realized by the
actual image of a circle, via an explicit ambient homeomorphism. -/
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped BigOperators

namespace WP.Topology.PlanarPuncturePartition

private def scaledProjection (s M : ℝ) (hM : M ≠ 0) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := ((p.1 + s*p.2)/M,p.2)
  invFun p := (M*p.1-s*p.2,p.2)
  left_inv p := by
    apply Prod.ext
    · change M*((p.1+s*p.2)/M)-s*p.2 = p.1
      rw [mul_div_cancel₀ _ hM,add_sub_cancel_right]
    · rfl
  right_inv p := by
    apply Prod.ext
    · change (M*p.1-s*p.2+s*p.2)/M = p.1
      rw [sub_add_cancel,mul_comm,mul_div_cancel_right₀ _ hM]
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def verticalShear (V : ℝ → ℝ) (hV : Continuous V) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1,p.2+V p.1)
  invFun p := (p.1,p.2-V p.1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hV.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hV.comp continuous_fst))

private theorem exists_distinct_projection {ι : Type*} [Fintype ι]
    (p : ι → ℂ) (hp : Function.Injective p) :
    ∃ s : ℝ, Function.Injective (fun i => (p i).re + s*(p i).im) := by
  let bad (ij : ι × ι) : ℝ := ((p ij.2).re - (p ij.1).re)/((p ij.1).im - (p ij.2).im)
  obtain ⟨s,_,hs⟩ := Set.infinite_univ.exists_notMem_finite (Set.finite_range bad)
  refine ⟨s,fun i j he => hp ?_⟩
  have him : (p i).im = (p j).im := by
    by_contra hn
    apply hs
    refine ⟨(i,j),?_⟩
    change (p i).re + s*(p i).im = (p j).re + s*(p j).im at he
    have hcross : (p j).re - (p i).re = s * ((p i).im - (p j).im) := by nlinarith only [he]
    exact (div_eq_iff (sub_ne_zero.mpr hn)).mpr hcross
  apply Complex.ext ?_ him
  change (p i).re + s*(p i).im = (p j).re + s*(p j).im at he
  rw [him] at he
  linarith

/-- A genuine plane homeomorphism puts exactly the prescribed finite marks
in the open unit disk. The separating circle misses every original mark. -/
theorem exists_homeomorph_separating_finite_marks {ι : Type*} [Fintype ι]
    (p : ι → ℂ) (hp : Function.Injective p) (S : Finset ι) :
    ∃ E : ℂ ≃ₜ ℂ,
      (∀ i ∈ S, ‖E (p i)‖ < 1) ∧ (∀ i ∉ S, 1 < ‖E (p i)‖) := by
  classical
  obtain ⟨s,hs⟩ := exists_distinct_projection p hp
  let v (i : ι) := (p i).re + s * (p i).im
  let M := 1 + ∑ i, |v i|
  have hM : 0 < M := by
    dsimp [M]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let x (i : ι) := v i/M
  have hx : Function.Injective x := fun i j h => hs (by
    dsimp [x] at h
    exact (div_left_inj' hM.ne').mp h)
  have hBound (i : ι) : |x i| < 1 := by
    have h := Finset.single_le_sum (f := fun j => |v j|)
      (fun j (_ : j ∈ Finset.univ) => abs_nonneg (v j)) (Finset.mem_univ i)
    rw [show x i = v i/M from rfl,abs_div,abs_of_pos hM,div_lt_one hM]
    dsimp [M]
    linarith
  let y (i : ι) := if i ∈ S then (0:ℝ) else 2
  let V (t : ℝ) : ℝ := ∑ i, (y i - (p i).im) *
    ∏ j ∈ Finset.univ.erase i, (t - x j)/(x i - x j)
  have hV : Continuous V := by
    unfold V
    fun_prop
  have hInterp (i : ι) : V (x i) = y i - (p i).im := by
    unfold V
    rw [Finset.sum_eq_single i]
    · rw [show (∏ j ∈ Finset.univ.erase i, (x i - x j)/(x i - x j)) = 1 from by
        apply Finset.prod_eq_one
        intro j hj
        exact div_self (sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hj).symm)),mul_one]
    · intro j _ hj
      rw [Finset.prod_eq_zero (i := i) (Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ i⟩)
        (by rw [sub_self,zero_div]),mul_zero]
    · simp
  let B := Complex.equivRealProdCLM.toHomeomorph
  let E := B.trans ((scaledProjection s M hM.ne').trans ((verticalShear V hV).trans B.symm))
  have hE (i : ι) : E (p i) = Complex.equivRealProdCLM.symm (x i,y i) := by
    change Complex.equivRealProdCLM.symm (x i,(p i).im+V (x i)) = _
    rw [hInterp]
    exact congrArg (fun u : ℝ => Complex.equivRealProdCLM.symm (x i,u)) (by ring)
  refine ⟨E,?_,?_⟩
  · intro i hi
    rw [hE,show y i = 0 from ite_eq_left hi,Complex.equivRealProdCLM_symm_apply]
    simpa using hBound i
  · intro i hi
    have hm : (E (p i)).im = 2 := by
      rw [hE,show y i = 2 from ite_eq_right hi,Complex.equivRealProdCLM_symm_apply]
      simp
    have h := Complex.abs_im_le_norm (E (p i))
    rw [hm,abs_of_pos (show (0:ℝ)<2 by norm_num)] at h
    linarith

end WP.Topology.PlanarPuncturePartition
