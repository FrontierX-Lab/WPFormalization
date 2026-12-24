import Papers.WP.Proof.Geometry.ActualPrimitiveCount

/-! The explicit already-proved genuine primitive packing bound has a
uniform linear-area exponential-length envelope. No count bound field is
introduced; all quantities are the existing actual packing arithmetic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Stage1.OrbitalGaussian
open WP.External.HyperbolicPacking WP.Critical.PrimitivePacking

lemma ceil_area_bound (d : ℝ) (hd : 0<d) (A : ℝ) (hA : 1≤A) :
    (Nat.ceil (A/d) : ℝ)≤(1/d+1)*A := by
  have hA0 : 0≤A := zero_le_one.trans hA
  have hc := (Nat.ceil_lt_add_one (div_nonneg hA0 hd.le)).le
  calc
    (Nat.ceil (A/d) : ℝ)≤A/d+1 := hc
    _ ≤ A/d+A := by linarith
    _ = _ := by ring

lemma diskArea_exp_upper (t : ℝ) (ht : 0≤t) : diskArea t≤2*Real.pi*Real.exp t := by
  have he := Real.exp_le_exp.mpr (show -t≤t by linarith)
  have hc : Real.cosh t≤Real.exp t := by rw [Real.cosh_eq];linarith
  unfold diskArea
  exact mul_le_mul_of_nonneg_left (by linarith : Real.cosh t-1≤Real.exp t) (by positivity)

/-- Constants precede BOTH the actual area bound and all lengths. -/
theorem primitiveCountBound_linear_exp :
    ∃C : ℝ,0<C ∧ ∀A : ℝ,1≤A → ∀L : ℝ,0≤L →
      (primitiveCountBound A L : ℝ)≤C*A*Real.exp L := by
  let a : ℝ := 4/Real.cosh epsilon
  let b : ℝ := diskArea (epsilon/4)
  let d : ℝ := diskArea (epsilon/2)
  let c : ℝ := epsilon+epsilon/2
  have ha : 0<a := by dsimp [a];positivity
  have hb : 0<b := diskArea_pos (by have := epsilon_pos;positivity)
  have hd : 0<d := diskArea_pos (by have := epsilon_pos;positivity)
  have hc : 0<c := by dsimp [c];have := epsilon_pos;positivity
  let B : ℝ := 2*Real.pi*Real.exp c/d+1
  have hB : 0<B := by dsimp [B];positivity
  let C : ℝ := (1/a+1)+(1/b+1)*B
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro A hA L hL
  have h1 := ceil_area_bound a ha A hA
  have h2 := ceil_area_bound b hb A hA
  have he1 : 1≤Real.exp L := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hL
  have hball : 0≤diskArea (L+c)/d := by
    exact div_nonneg (diskArea_pos (by linarith)).le hd.le
  have h3 : (Nat.ceil (diskArea (L+c)/d) : ℝ)≤B*Real.exp L := by
    calc
      (Nat.ceil (diskArea (L+c)/d) : ℝ) ≤ diskArea (L+c)/d+1 := (Nat.ceil_lt_add_one hball).le
      _ ≤ (2*Real.pi*Real.exp (L+c))/d+1 :=
        by
          have hh:=div_le_div_of_nonneg_right (diskArea_exp_upper (L+c) (by linarith)) hd.le
          linarith only [hh]
      _ ≤ (2*Real.pi*Real.exp (L+c))/d+Real.exp L := by linarith
      _ = B*Real.exp L := by dsimp [B];rw [Real.exp_add];ring
  have hprod := mul_le_mul h2 h3 (by positivity : (0 : ℝ)≤(Nat.ceil (diskArea (L+c)/d) : ℝ))
    (by positivity : (0 : ℝ)≤(1/b+1)*A)
  have hthin : (1/a+1)*A≤(1/a+1)*A*Real.exp L :=
    le_mul_of_one_le_right (by positivity) he1
  unfold primitiveCountBound
  rw [max_eq_left hL]
  push_cast
  rw [add_assoc L epsilon (epsilon/2)]
  change (Nat.ceil (A/a) : ℝ)+(Nat.ceil (A/b) : ℝ)*(Nat.ceil (diskArea (L+c)/d) : ℝ)≤C*A*Real.exp L
  calc
    _ ≤ (1/a+1)*A+(1/b+1)*A*(B*Real.exp L) := add_le_add h1 hprod
    _ ≤ (1/a+1)*A*Real.exp L+(1/b+1)*A*(B*Real.exp L) := by linarith only [hthin]
    _ = C*A*Real.exp L := by dsimp [C];ring

end WP.V5.Stage1.OrbitalGaussian
