import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalUnionBound

/-! The complete physical WP probability bound at the end of R.4.
The deterministic comparison with the cusp-zero form is separate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set MeasureTheory
open scoped BigOperators Classical ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External WP.RandomGeometry
universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- The complete Appendix R.4 bound for the six sector integrals. -/
theorem original_penalty_six_integrals_bound
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T) :
    ∃ C K u₀ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < u₀ ∧ ∃ g₀ : ℕ,
      ∀ g n : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n →
        ∀ β u : ℝ, 0 < u → u ≤ u₀ → 4*Real.pi*u ≤ β →
          let θ := 2*Real.pi*u/(β-2*Real.pi*u)
          (∑ i : Fin 6, ∫⁻ X, physicalPenaltyCounts T u θ X i ∂wpProbability G g n) ≤
            ENNReal.ofReal (C*((n:ℝ)^2/Real.sqrt (g:ℝ)*u^6+u^2/Real.sqrt (n:ℝ))) := by
  obtain ⟨C_L,K_L,u_L,hCL,hKL,huL,g_L,hLarge⟩ :=
    actual_physical_large_boundary_weighted_sum T RG MI
  obtain ⟨C_S,K_S,hCS,hKS,g_S,hSmall⟩ :=
    actual_physical_small_boundary_weighted_row T RG MI
  obtain ⟨C_N,K_N,u_N,hCN,hKN,huN,g_N,hNone⟩ :=
    actual_physical_no_complement_weighted_sum T RG MI
  let K := max K_L (max K_S K_N)
  let u₀ := min u_L (min 1 u_N)
  refine ⟨C_L+4*C_S+C_N,K,u₀,by positivity,hKL.trans (le_max_left _ _),
    lt_min huL (lt_min zero_lt_one huN),max 1 (max g_L (max g_S g_N)),?_⟩
  intro g n hg hn β u hu hu₀ hβ
  have hg' : max g_L (max g_S g_N) ≤ g := (le_max_right _ _).trans hg
  have hgL : g_L ≤ g := (le_max_left _ _).trans hg'
  have hgS : g_S ≤ g := ((le_max_left _ _).trans (le_max_right _ _)).trans hg'
  have hgN : g_N ≤ g := ((le_max_right _ _).trans (le_max_right _ _)).trans hg'
  have hnK (c : ℝ) (hc : c ≤ K) : c*(g:ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans hn
  have hnL := hnK K_L (le_max_left _ _)
  have hnS := hnK K_S ((le_max_left _ _).trans (le_max_right _ _))
  have hnN := hnK K_N ((le_max_right _ _).trans (le_max_right _ _))
  have huL : u ∈ Icc (0:ℝ) u_L := ⟨hu.le,hu₀.trans (min_le_left _ _)⟩
  have huS : u ∈ Icc (0:ℝ) 1 := ⟨hu.le,hu₀.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have huN : u ∈ Icc (0:ℝ) u_N := ⟨hu.le,hu₀.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  let θ := 2*Real.pi*u/(β-2*Real.pi*u)
  have hp : 0 < 2*Real.pi*u := by positivity
  have hden : 0 < β-2*Real.pi*u := by linarith only [hp,hβ]
  have hθ : θ ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hp.le hden.le,(div_le_one hden).2 (by linarith only [hβ])⟩
  let A := (n:ℝ)^2/Real.sqrt (g:ℝ)*u^6
  let B := u^2/Real.sqrt (n:ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let numerical : Fin 6 → ℝ := ![C_L*A,C_S*B,C_S*B,C_S*B,C_S*B,C_N*B]
  have hNum (i : Fin 6) : 0 ≤ numerical i := by
    fin_cases i <;> dsimp [numerical] <;> positivity
  have hInt (i : Fin 6) :
      (∫⁻ X, physicalPenaltyCounts T u θ X i ∂wpProbability G g n) ≤ ENNReal.ofReal (numerical i) := by
    fin_cases i
    · change (∫⁻ X, largePhysicalPenaltyCount T (3*g+n-3) g u θ X ∂wpProbability G g n) ≤ ENNReal.ofReal (C_L*A)
      rw [large_physical_penalty_count_integral T RG MI]
      simpa only [A,mul_assoc] using hLarge g n (3*g+n-3) g hgL hnL u huL θ hθ
    · change (∫⁻ X, smallPhysicalPenaltyRowCount T 1 0 1 (g-1) u θ X ∂wpProbability G g n) ≤ ENNReal.ofReal (C_S*B)
      rw [small_physical_penalty_row_count_integral T RG MI]
      have h := hSmall g n hgS hnS 0 1 (fun _ => 1) (fun _ => le_rfl)
        (Or.inl ⟨rfl,by simp,rfl⟩) u huS θ hθ
      simpa only [B,Fin.sum_univ_one,Nat.zero_add,ite_true,mul_div_assoc] using h
    · change (∫⁻ X, smallPhysicalPenaltyRowCount T 2 1 1 (g-1) u θ X ∂wpProbability G g n) ≤ ENNReal.ofReal (C_S*B)
      rw [small_physical_penalty_row_count_integral T RG MI]
      have h := hSmall g n hgS hnS 1 1 (fun _ => 1) (fun _ => le_rfl)
        (Or.inr (Or.inl ⟨rfl,by simp,rfl⟩)) u huS θ hθ
      simpa only [B,Fin.sum_univ_one,Nat.reduceAdd,ite_true,mul_div_assoc] using h
    · change (∫⁻ X, smallPhysicalPenaltyRowCount T 2 0 1 (g-2) u θ X ∂wpProbability G g n) ≤ ENNReal.ofReal (C_S*B)
      rw [small_physical_penalty_row_count_integral T RG MI]
      have h := hSmall g n hgS hnS 0 1 (fun _ => 2) (fun _ => by decide +revert)
        (Or.inr (Or.inr (Or.inl ⟨rfl,by simp,rfl⟩))) u huS θ hθ
      simpa only [B,Fin.sum_univ_one,Nat.zero_add,show ¬ (2:ℕ)=1 by decide,
        ite_false,mul_div_assoc] using h
    · change (∫⁻ X, smallPhysicalPenaltyRowCount T 2 0 2 (g-2) u θ X ∂wpProbability G g n) ≤ ENNReal.ofReal (C_S*B)
      rw [small_physical_penalty_row_count_integral T RG MI]
      have h := hSmall g n hgS hnS 0 2 (fun _ => 1) (fun _ => le_rfl)
        (Or.inr (Or.inr (Or.inr ⟨rfl,by simp,rfl⟩))) u huS θ hθ
      simpa only [B,Fin.sum_univ_two,Nat.zero_add,Nat.reduceAdd,
        show ¬ (2:ℕ)=1 by decide,ite_false,mul_div_assoc] using h
    · change (∫⁻ X, noComplementPhysicalPenaltyCount T (3*g+n-3) u θ X ∂wpProbability G g n) ≤ ENNReal.ofReal (C_N*B)
      rw [no_complement_physical_penalty_count_integral T RG MI]
      simpa only [B,mul_div_assoc] using hNone g n (3*g+n-3) hgN hnN u huN θ hθ
  calc
    _ ≤ ∑ i : Fin 6, ENNReal.ofReal (numerical i) :=
      Finset.sum_le_sum (fun i _ => hInt i)
    _ = ENNReal.ofReal (∑ i : Fin 6, numerical i) :=
      (ENNReal.ofReal_sum_of_nonneg (fun i _ => hNum i)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = C_L*A+(4*C_S+C_N)*B := by
          simp [numerical,Fin.sum_univ_succ]
          ring
        _ ≤ (C_L+4*C_S+C_N)*(A+B) := by
          nlinarith [mul_nonneg hA hCS.le,mul_nonneg hA hCN.le,mul_nonneg hB hCL.le]

/-- The genuine WP probability of a proper cheap marked geodesic
subsurface, with every topological sector included. -/
theorem actual_cheap_marked_penalty_probability
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T) :
    ∃ C K u₀ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < u₀ ∧ ∃ g₀ : ℕ,
      ∀ g n : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n →
        ∀ β u : ℝ, 0 < u → u ≤ u₀ → 4*Real.pi*u ≤ β →
          wpProbability G g n (hasCheapMarkedPenaltyCut T β u) ≤
            ENNReal.ofReal (C*((n:ℝ)^2/Real.sqrt (g:ℝ)*u^6+u^2/Real.sqrt (n:ℝ))) := by
  obtain ⟨C,K,u₀,hC,hK,hu₀,g₀,hS⟩ := original_penalty_six_integrals_bound T RG MI
  refine ⟨C,K,u₀,hC,hK,hu₀,max 1 g₀,?_⟩
  intro g n hg hn β u hu hU hβ
  exact (cheap_marked_penalty_measure_le_counts T RG MI ((le_max_left _ _).trans hg) β u hu hβ).trans
    (hS g n ((le_max_right _ _).trans hg) hn β u hu hU hβ)

end WP.V5.DenseGeometry
