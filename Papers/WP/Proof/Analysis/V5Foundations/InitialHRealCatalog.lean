import Papers.WP.Proof.Analysis.V5Foundations.InitialHSturmEnergy
import Papers.WP.Proof.Analysis.TrigSaddle
/-! An exhaustive ordered H0 zero catalog from ordinary real sine intervals. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsInitialHProof
open WP.Analysis Set

lemma signed_trigDen_strictMono (n:ℕ) :
    StrictMonoOn (fun t:ℝ => (-1:ℝ)^n*trigDen t)
      (Icc ((n:ℝ)*Real.pi) (((n:ℝ)+1)*Real.pi)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (trigDen_continuous.const_mul _).continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [((trigDen_hasDerivAt t).const_mul _).deriv]
  have hs : 0<Real.sin (t-(n:ℝ)*Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  rw [Real.sin_sub_nat_mul_pi] at hs
  have ht0 : 0<t := lt_of_le_of_lt (by positivity) ht.1
  convert mul_pos ht0 hs using 1; ring

lemma signed_trigDen_endpoints (n:ℕ) (hn:1≤n) :
    (-1:ℝ)^n*trigDen ((n:ℝ)*Real.pi)<0 ∧
      0<(-1:ℝ)^n*trigDen (((n:ℝ)+1/2)*Real.pi) := by
  have hs : (-1:ℝ)^n*(-1)^n=1 := by rw [← mul_pow];norm_num
  have hl : (-1:ℝ)^n*trigDen ((n:ℝ)*Real.pi)= -(n:ℝ)*Real.pi := by
    rw [trigDen,Real.sin_nat_mul_pi,Real.cos_nat_mul_pi]
    linear_combination -(n:ℝ)*Real.pi*hs
  have hr : (-1:ℝ)^n*trigDen (((n:ℝ)+1/2)*Real.pi)=1 := by
    rw [show ((n:ℝ)+1/2)*Real.pi=Real.pi/2+(n:ℝ)*Real.pi by ring,
      trigDen,Real.sin_add_nat_mul_pi,Real.cos_add_nat_mul_pi,
      Real.sin_pi_div_two,Real.cos_pi_div_two]
    simpa using hs
  rw [hl,hr]
  constructor
  · have hnR : (1:ℝ)≤n := by exact_mod_cast hn
    have hp : 0<(n:ℝ)*Real.pi := mul_pos (by linarith) Real.pi_pos
    linarith
  · exact zero_lt_one

lemma trigDen_positive_catalog :
    ∃u:ℕ→ℝ,StrictMono u ∧
      (∀j:ℕ,u j∈Ioo (((j:ℝ)+1)*Real.pi) (((j:ℝ)+3/2)*Real.pi)) ∧
      (∀t:ℝ,0<t → (trigDen t=0 ↔ ∃j,t=u j)) := by
  have hex (j:ℕ) : ∃t:ℝ,
      t∈Ioo (((j:ℝ)+1)*Real.pi) (((j:ℝ)+3/2)*Real.pi) ∧ trigDen t=0 := by
    have he := signed_trigDen_endpoints (j+1) (by omega)
    push_cast at he
    obtain ⟨t,ht,hzero⟩ := intermediate_value_Ioo
      (show ((j:ℝ)+1)*Real.pi≤((j:ℝ)+1+1/2)*Real.pi by nlinarith [Real.pi_pos])
      (trigDen_continuous.const_mul ((-1:ℝ)^(j+1))).continuousOn he
    refine ⟨t,by constructor <;> linarith [ht.1,ht.2],?_⟩
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (by norm_num))
  choose u hu using hex
  have hpos (j:ℕ) : 0<u j := lt_of_lt_of_le (by positivity) (hu j).1.1.le
  refine ⟨u,?_,fun j => (hu j).1,?_⟩
  · intro i j hij
    have hijR : (i:ℝ)+1≤j := by exact_mod_cast hij
    nlinarith [((hu i).1).2,((hu j).1).1,Real.pi_pos]
  · intro t ht
    constructor
    · intro hzero
      have htpi : Real.pi<t := by
        by_contra hn
        exact (trigDen_pos t ⟨ht,le_of_not_gt hn⟩).ne' hzero
      let n := ⌊t/Real.pi⌋₊
      have hnl : (n:ℝ)*Real.pi≤t :=
        (le_div_iff₀ Real.pi_pos).mp (Nat.floor_le (by positivity : 0≤t/Real.pi))
      have hnr : t<((n:ℝ)+1)*Real.pi :=
        (div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (t/Real.pi))
      have hn : 1≤n := by
        apply Nat.le_floor
        simpa using (one_lt_div Real.pi_pos).mpr htpi |>.le
      have htmem : t∈Icc ((n:ℝ)*Real.pi) (((n:ℝ)+1)*Real.pi) := ⟨hnl,hnr.le⟩
      have humem : u (n-1)∈Icc ((n:ℝ)*Real.pi) (((n:ℝ)+1)*Real.pi) := by
        have hc : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub hn];norm_num
        have hh := (hu (n-1)).1
        rw [hc] at hh
        constructor <;> nlinarith [hh.1,hh.2,Real.pi_pos]
      refine ⟨n-1,?_⟩
      apply (signed_trigDen_strictMono n).injOn htmem humem
      dsimp only
      rw [hzero,(hu (n-1)).2]
    · rintro ⟨j,rfl⟩
      exact (hu j).2

lemma initial_h_ordered_simple_zeros :
    ∃ρ:ℕ→ℝ,StrictMono ρ ∧ (∀j,0<ρ j) ∧
      (∀z:ℂ,H 0 z=0 ↔ ∃j,z=(ρ j:ℂ)) ∧
      (∀j,deriv (H 0) (ρ j)≠0) := by
  obtain ⟨u,hum,hub,huall⟩ := trigDen_positive_catalog
  have hup (j:ℕ) : 0<u j := lt_trans (mul_pos (by positivity) Real.pi_pos) (hub j).1
  let ρ : ℕ→ℝ := fun j => (u j)^2/2
  have hρp (j:ℕ) : 0<ρ j := by dsimp [ρ];exact div_pos (sq_pos_of_pos (hup j)) (by norm_num)
  have hroot (j:ℕ) : H 0 (ρ j)=0 := by
    have he := initial_h_weighted_sine (u j:ℂ)
    have htrig := (huall (u j) (hup j)).mpr ⟨j,rfl⟩
    have hc : Complex.sin (u j:ℂ)-(u j:ℂ)*Complex.cos (u j:ℂ)=0 := by
      rw [← Complex.ofReal_sin,← Complex.ofReal_cos,← Complex.ofReal_mul,← Complex.ofReal_sub]
      exact_mod_cast htrig
    rw [hc,mul_zero] at he
    have harg : (u j:ℂ)^2/2=(ρ j:ℂ) := by dsimp [ρ];push_cast;ring
    rw [harg] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hup j))))
  refine ⟨ρ,?_,hρp,?_,fun j => initial_h_zero_simple _ (hroot j)⟩
  · intro i j hij
    have hlt := hum hij
    dsimp [ρ]
    nlinarith [hup i,hup j]
  · intro z
    constructor
    · intro hz
      have hr := initial_h_zero_real_pos z hz
      have hzreal : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hr.1]
      let t := Real.sqrt (2*z.re)
      have ht : 0<t := Real.sqrt_pos.mpr (by linarith [hr.2])
      have ht2 : t^2=2*z.re := Real.sq_sqrt (by linarith [hr.2])
      have harg : (t:ℂ)^2/2=z := by rw [hzreal];exact_mod_cast (show t^2/2=z.re by linarith)
      have he := initial_h_weighted_sine (t:ℂ)
      rw [harg,hz,mul_zero] at he
      have htrig : trigDen t=0 := by
        have hc : (trigDen t:ℂ)=Complex.sin (t:ℂ)-(t:ℂ)*Complex.cos (t:ℂ) := by
          simp only [trigDen,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sin,Complex.ofReal_cos]
        rw [← hc] at he
        exact Complex.ofReal_injective ((mul_eq_zero.mp he.symm).resolve_left (by norm_num : (3:ℂ)≠0))
      obtain ⟨j,hj⟩ := (huall t ht).mp htrig
      refine ⟨j,?_⟩
      rw [← harg,hj]
      dsimp [ρ]
      push_cast
      ring
    · rintro ⟨j,rfl⟩
      exact hroot j

end WP.V5.FoundationsInitialHProof
