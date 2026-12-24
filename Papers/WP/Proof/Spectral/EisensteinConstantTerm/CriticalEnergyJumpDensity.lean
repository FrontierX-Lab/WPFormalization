import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ResolventBoundaryParameter
import Mathlib.Data.Set.Countable
import Mathlib.Topology.ContinuousOn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The critical (s)-parameter jump as a positive density in the original
real Laplacian energy coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set
open scoped ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

def criticalEnergyParameter (x : ℝ) : ℂ := rightLowerBoundaryParameter x 0

theorem critical_energy_parameter_formula {x : ℝ} (hx : 1/4<x) :
    criticalEnergyParameter x=(1/2:ℂ)+(Real.sqrt (x-1/4):ℂ)*Complex.I :=
  right_lower_boundary_parameter_zero hx

theorem critical_energy_parameter_continuous : Continuous criticalEnergyParameter := by
  have h : Continuous (fun x : ℝ => (x,(0:ℝ))) := continuous_id.prodMk continuous_const
  exact right_lower_boundary_parameter_continuous.comp h

theorem critical_energy_parameter_has_critical_real_part {x : ℝ} (hx : 1/4<x) :
    (criticalEnergyParameter x).re=1/2 := by
  rw [critical_energy_parameter_formula hx]
  norm_num [Complex.add_re,Complex.mul_re]

theorem critical_energy_parameter_im {x : ℝ} (hx : 1/4<x) :
    (criticalEnergyParameter x).im=Real.sqrt (x-1/4) := by
  rw [critical_energy_parameter_formula hx]
  norm_num [Complex.add_im,Complex.mul_im]

theorem critical_energy_parameter_reflected {x : ℝ} (hx : 1/4<x) :
    conj (criticalEnergyParameter x)=1-criticalEnergyParameter x := by
  apply Complex.ext
  · rw [Complex.conj_re,Complex.sub_re,Complex.one_re,critical_energy_parameter_has_critical_real_part hx]
    norm_num
  · rw [Complex.conj_im,Complex.sub_im,Complex.one_im,zero_sub]

theorem critical_energy_parameter_injOn :
    InjOn criticalEnergyParameter (Ioi (1/4:ℝ)) := by
  intro x hx y hy h
  have hi := congrArg Complex.im h
  rw [critical_energy_parameter_im hx,critical_energy_parameter_im hy] at hi
  have hEq := congrArg (fun r : ℝ => r^2) hi
  rw [Real.sq_sqrt (sub_nonneg.mpr hx.le),Real.sq_sqrt (sub_nonneg.mpr hy.le)] at hEq
  linarith only [hEq]

/-- Critical parameters of a closed countable exceptional set and its
reflection remove only a countable closed relative subset of the open
real continuous energy interval. -/
theorem critical_regular_energy_open_countable_complement
    (S : Set ℂ) (hS : IsClosed S) (hCount : S.Countable) :
    let b := criticalEnergyParameter
    let U := {x : ℝ | 1/4<x ∧ b x∉S ∧ conj (b x)∉S}
    IsOpen U ∧ (Ioi (1/4:ℝ) \ U).Countable := by
  dsimp only
  let b := criticalEnergyParameter
  let c (x : ℝ) := conj (b x)
  have hc : Continuous c := Complex.continuous_conj.comp critical_energy_parameter_continuous
  have hO : IsOpen ((Ioi (1/4:ℝ) ∩ b ⁻¹' Sᶜ) ∩ c ⁻¹' Sᶜ) :=
    (isOpen_Ioi.inter (hS.isOpen_compl.preimage critical_energy_parameter_continuous)).inter
      (hS.isOpen_compl.preimage hc)
  have hSet : {x : ℝ | 1/4<x ∧ b x∉S ∧ c x∉S} =
      (Ioi (1/4:ℝ) ∩ b ⁻¹' Sᶜ) ∩ c ⁻¹' Sᶜ := by ext x; exact and_assoc.symm
  change IsOpen {x : ℝ | 1/4<x ∧ b x∉S ∧ c x∉S} ∧ _
  refine ⟨hSet ▸ hO,?_⟩
  have hB : (Ioi (1/4:ℝ) ∩ b ⁻¹' S).Countable :=
    (show MapsTo b (Ioi (1/4:ℝ) ∩ b ⁻¹' S) S from fun _ h => h.2).countable_of_injOn
      (critical_energy_parameter_injOn.mono inter_subset_left) hCount
  have hC : (Ioi (1/4:ℝ) ∩ c ⁻¹' S).Countable :=
    (show MapsTo c (Ioi (1/4:ℝ) ∩ c ⁻¹' S) S from fun _ h => h.2).countable_of_injOn
      (fun x hx y hy he => critical_energy_parameter_injOn hx.1 hy.1 (by
        simpa only [c,Complex.conj_conj] using congrArg (fun z : ℂ => conj z) he)) hCount
  apply (hB.union hC).mono
  intro x hx
  by_cases hb : b x∈S
  · exact Or.inl ⟨hx.1,hb⟩
  · exact Or.inr ⟨hx.1, by by_contra hn; exact hx.2 ⟨hx.1,hb,hn⟩⟩

/-- The positive spectral normalization of a genuine reflected jump. -/
theorem critical_jump_normalized_energy_density (F : ℂ→ℂ)
    {x q : ℝ} (hx : 1/4<x)
    (h : F (criticalEnergyParameter x)-F (1-criticalEnergyParameter x)=
      (2*criticalEnergyParameter x-1)⁻¹*(q:ℂ)) :
    (F (conj (criticalEnergyParameter x))-F (criticalEnergyParameter x)).im/(2*Real.pi) =
      q/(4*Real.pi*Real.sqrt (x-1/4)) := by
  rw [critical_energy_parameter_reflected hx,show F (1-criticalEnergyParameter x)-F (criticalEnergyParameter x)=
    -(F (criticalEnergyParameter x)-F (1-criticalEnergyParameter x)) by ring,h]
  let r := Real.sqrt (x-1/4)
  have hr : 0<r := Real.sqrt_pos.mpr (sub_pos.mpr hx)
  have hRe : (2*criticalEnergyParameter x-1).re=0 := by
    norm_num [Complex.sub_re,Complex.mul_re,critical_energy_parameter_has_critical_real_part hx]
  have hIm : (2*criticalEnergyParameter x-1).im=2*r := by
    norm_num [Complex.sub_im,Complex.mul_im,critical_energy_parameter_im hx,r]
  simp only [Complex.neg_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,
    Complex.inv_im,Complex.normSq_apply,hRe,hIm]
  change _ = q/(4*Real.pi*r)
  field_simp [Real.pi_ne_zero,hr.ne']
  ring

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
