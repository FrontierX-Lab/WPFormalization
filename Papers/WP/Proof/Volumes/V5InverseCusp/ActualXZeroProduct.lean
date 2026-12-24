import Papers.WP.Proof.External.V5InverseAnalyticInputs
import Papers.WP.Proof.Analysis.BesselDictionary

/-! The source's X/z product and exhaustive positive zeros follow from the
standard J1 theorem under the exact squared-root dictionary. The algebraic
transport, enumeration normalization and unconditional product are proved. -/
noncomputable section
namespace WP.V5.Stage1.InverseCusp
open WP WP.Analysis Set Filter
open scoped Topology

lemma actual_X_zero_product :
    ∃ β : ℕ → ℝ, (∀ n, 0 < β n) ∧ StrictMono β ∧ Tendsto β atTop atTop ∧
      (∀ z : ℂ, z ≠ 0 → (X z=0 ↔ ∃ n : ℕ, z=(β n:ℂ))) ∧
      (∀ z : ℂ, HasProd (fun n : ℕ => 1-z/(β n:ℂ)) (if z=0 then 1 else X z/z)) := by
  obtain ⟨j,hj,hmono,htop,hzero,hprod⟩ := Classical.besselJ1_positive_zero_product
  let β : ℕ → ℝ := fun n => (j n)^2/4
  have hβ : ∀ n, 0 < β n := fun n => div_pos (sq_pos_of_pos (hj n)) (by norm_num)
  have hβmono : StrictMono β := by
    intro n m hnm
    have he := hmono hnm
    dsimp only [β]
    nlinarith only [he,hj n,hj m]
  have hβtop : Tendsto β atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp htop).atTop_div_const (by norm_num : (0:ℝ)<4)
  have htsq (z : ℂ) : (2*Complex.sqrt z)^2=4*z := by
    rw [mul_pow,WP.complex_sqrt_sq]
    norm_num
  have htne (z : ℂ) (hz : z≠0) : 2*Complex.sqrt z≠0 := by
    intro ht
    have hs := htsq z
    rw [ht,zero_pow (by decide : (2:ℕ)≠0)] at hs
    exact hz ((mul_eq_zero.mp hs.symm).resolve_left (by norm_num))
  refine ⟨β,hβ,hβmono,hβtop,?_,?_⟩
  · intro z hz
    rw [X_eq_sqrt_besselJ1,mul_eq_zero]
    have hsne : Complex.sqrt z≠0 := by
      intro hs
      exact htne z hz (by rw [hs,mul_zero])
    rw [or_iff_right hsne,hzero _ (htne z hz)]
    constructor
    · rintro ⟨n,he|he⟩
      all_goals
        refine ⟨n,?_⟩
        have hs := htsq z
        rw [he] at hs
        dsimp only [β]
        push_cast
        linear_combination -(1/4:ℂ)*hs
    · rintro ⟨n,rfl⟩
      refine ⟨n,?_⟩
      apply (sq_eq_sq_iff_eq_or_eq_neg).mp
      rw [htsq]
      dsimp only [β]
      push_cast
      ring
  · intro z
    by_cases hz : z=0
    · subst z
      simp only [zero_div,sub_zero,ite_true]
      exact hasProd_one
    · let t : ℂ := 2*Complex.sqrt z
      have ht : t≠0 := htne z hz
      have hs : (Complex.sqrt z)^2=z := WP.complex_sqrt_sq z
      have hsne : Complex.sqrt z≠0 := by
        intro he
        exact ht (by dsimp [t];rw [he,mul_zero])
      have hfactor (n : ℕ) : 1-z/(β n:ℂ)=1-t^2/(j n:ℂ)^2 := by
        dsimp only [β,t]
        push_cast
        rw [htsq]
        field_simp
      have hp := (hprod t).congr_fun hfactor
      rw [ite_eq_right ht] at hp
      have hvalue : 2*besselJ₁ t/t=X z/z := by
        rw [X_eq_sqrt_besselJ1]
        dsimp only [t]
        have hb : besselJ₁ (2*Complex.sqrt z)=besselJ₁ t := rfl
        rw [hb]
        field_simp [hsne,hz]
        linear_combination -besselJ₁ t*hs
      simpa only [ite_eq_right hz,←hvalue] using hp

end WP.V5.Stage1.InverseCusp
