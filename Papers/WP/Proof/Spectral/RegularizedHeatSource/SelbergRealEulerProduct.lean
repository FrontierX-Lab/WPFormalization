import Papers.WP.Proof.Spectral.RegularizedHeatSource.FullOrbitalMellin
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! The real Selberg Euler product in its half-plane of convergence, with
both orientations and no square-root convention. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set MeasureTheory Real WP.Geometry.HyperbolicModel
open WP.Geometry.ActualOrientedPrimitive WP.V5.Stage1.OrbitalGaussian
open scoped MatrixGroups UpperHalfPlane ENNReal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hf : OrbitSurface.area Γ univ≠⊤)

/-- The original primitive-oriented Euler product, restricted to real s. -/
def actualOrientedSelbergEulerReal (s : ℝ) : ℝ :=
  ∏' p : Primitive Γ × ℕ, (1-exp (-(s+(p.2:ℝ))*length Γ p.1))

include hf in
/-- The entire printed Selberg product converges positively, with its
negative logarithm equal to the absolute repeated-term series. -/
theorem actual_real_euler_product_log (s : ℝ) (hs : 1<s) :
    HasProd (fun p : Primitive Γ × ℕ => 1-exp (-(s+(p.2:ℝ))*length Γ p.1))
      (exp (-(∑' p, orientedSelbergLogTerm Γ s p))) ∧
    0 < actualOrientedSelbergEulerReal Γ s ∧
    -log (actualOrientedSelbergEulerReal Γ s) = ∑' p, orientedSelbergLogTerm Γ s p := by
  let Ω := Primitive Γ × ℕ
  let Q (p : Ω) := 1-exp (-(s+(p.2:ℝ))*length Γ p.1)
  let u (p : Ω) := ((p.2:ℝ)+1)*length Γ p.1
  let a (r : Ω×ℕ) := exp (-(s+(r.2:ℝ))*u r.1)/((r.1.2:ℝ)+1)
  have hQ (p : Ω) : 0<Q p := by
    have hs' : 0<s+(p.2:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) p.2]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hs') (length_pos Γ p.1)))
  have hU (p : Ω) : 0<u p := by dsimp [u]; positivity [length_pos Γ p.1]
  have hN (r : Ω×ℕ) : 0≤a r := by dsimp [a]; positivity
  have hRow (p : Ω) : Summable (fun j => a (p,j)) ∧
      (∑' j, a (p,j)) = orientedSelbergLogTerm Γ s p := by
    have hExp : ‖exp (-(u p))‖<1 := by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hU p))
    let C := exp (-s*u p)/((p.2:ℝ)+1)
    have he (j : ℕ) : a (p,j)=C*(exp (-(u p)))^j := by
      unfold a C
      rw [←Real.exp_nat_mul,show -(s+(j:ℝ))*u p = -s*u p+(j:ℝ)*(-(u p)) by ring,Real.exp_add]
      ring
    simp_rw [he]
    refine ⟨(summable_geometric_of_norm_lt_one hExp).mul_left C,?_⟩
    rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hExp]
    change C*(1-exp (-(u p)))⁻¹ = exp (-s*u p)/(((p.2:ℝ)+1)*(1-exp (-(u p))))
    unfold C
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hSA : Summable a :=
    (summable_prod_of_nonneg hN).2 ⟨fun p=>(hRow p).1,
      by simp_rw [fun p => (hRow p).2]; exact actual_oriented_selberg_log_summable Γ hf s hs⟩
  let sw : Ω×ℕ ≃ Ω×ℕ :=
    ⟨fun r => ((r.1.1,r.2),r.1.2),fun r => ((r.1.1,r.2),r.1.2),
      fun ⟨⟨_,_⟩,_⟩=>rfl,fun ⟨⟨_,_⟩,_⟩=>rfl⟩
  have hSS : Summable (a ∘ sw) := sw.summable_iff.mpr hSA
  have hLog (p : Ω) : (∑' m, (a ∘ sw) (p,m)) = -log (Q p) := by
    let x := exp (-(s+(p.2:ℝ))*length Γ p.1)
    have hx : |x|<1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact sub_pos.mp (hQ p)
    have h : HasSum (fun m : ℕ => x^(m+1)/((m:ℝ)+1)) (-log (Q p)) := by
      simpa only [Q,x,Nat.cast_add,Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one hx
    have he : (fun m : ℕ => (a ∘ sw) (p,m)) = (fun m : ℕ => x^(m+1)/((m:ℝ)+1)) := by
      funext m
      change exp (-(s+(p.2:ℝ))*(((m:ℝ)+1)*length Γ p.1))/((m:ℝ)+1) =
        x^(m+1)/((m:ℝ)+1)
      dsimp [x]
      rw [←Real.exp_nat_mul]
      push_cast
      congr 2
      ring
    rw [he]
    exact h.tsum_eq

  have hLogS : Summable (fun p => -log (Q p)) := hSS.prod.congr hLog
  have hLogT : (∑' p, -log (Q p)) = ∑' p, orientedSelbergLogTerm Γ s p := by
    calc
      _ = ∑' p, ∑' m, (a ∘ sw) (p,m) := tsum_congr (fun p=>(hLog p).symm)
      _ = ∑' r,(a ∘ sw) r := hSS.tsum_prod.symm
      _ = ∑' r,a r := sw.tsum_eq a
      _ = ∑' p,∑' j,a (p,j) := hSA.tsum_prod
      _ = _ := tsum_congr (fun p=>(hRow p).2)
  have hsum : HasSum (fun p => log (Q p)) (-(∑' p,orientedSelbergLogTerm Γ s p)) := by
    rw [←hLogT]
    simpa only [neg_neg] using hLogS.hasSum.neg
  have hprod := Real.hasProd_of_hasSum_log hQ hsum
  have hE : actualOrientedSelbergEulerReal Γ s =
      exp (-(∑' p,orientedSelbergLogTerm Γ s p)) := hprod.tprod_eq
  refine ⟨hprod,?_,?_⟩
  · rw [hE]
    positivity
  · rw [hE,Real.log_exp,neg_neg]

include hf in
/-- Actual Mellin-to-Euler identification in the original convergent
real half-plane. The continuation at s=1 is a subsequent step. -/
theorem actual_full_orbital_heat_mellin_euler (s : ℝ) (hs : 1<s) :
    0 < actualOrientedSelbergEulerReal Γ s ∧
      IntegrableOn (fun t : ℝ => exp (-(s*(s-1))*t)*(actualHeatOrbitalTail Γ (fun _=>0) (t:ℂ)).re/t) (Ioi (0:ℝ)) ∧
      (∫ t in Ioi (0:ℝ), exp (-(s*(s-1))*t)*(actualHeatOrbitalTail Γ (fun _=>0) (t:ℂ)).re/t) =
        -log (actualOrientedSelbergEulerReal Γ s) := by
  obtain ⟨hi,he⟩ := actual_full_orbital_heat_mellin Γ hf s hs
  obtain ⟨-,hp,hL⟩ := actual_real_euler_product_log Γ hf s hs
  exact ⟨hp,hi,he.trans hL.symm⟩

end WP.V5.Stage1.RegularizedHeat
