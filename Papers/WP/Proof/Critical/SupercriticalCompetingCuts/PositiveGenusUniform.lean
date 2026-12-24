import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PositiveGenus

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.CompetingCuts
open WP WP.V5.DenseGeometry

/-- The TRUE two-positive-genus cut integral, including its original 1/r!
and ALL cusp allocations, has factorial rank decay with constants uniform
before ALL g,n,i,j,r and u in the unchanged original range. -/
theorem positive_genus_integral_uniform (P : PsiTheory) (M : ℝ) (hM : 0 < M) :
    ∃ D c u₀ : ℝ, 0 < D ∧ 0 < c ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∃ g₀ n₀ : ℕ, 2 ≤ g₀ ∧ 2 ≤ n₀ ∧ ∀ g n : ℕ,
      g₀ ≤ g → n₀ ≤ n → (n:ℝ) ≤ M*(g:ℝ) →
      ∀ i j r : ℕ, 1 ≤ i → 1 ≤ j → 1 ≤ r → i+j+r=g+1 →
      complexity i r ≤ complexity j r → ∀ u ∈ Icc (0:ℝ) u₀,
      positiveGenusIntegralBound P g n i j r u ≤
        (D*u^2)^r / (r.factorial:ℝ) / (g:ℝ) *
          (Real.exp (-c*(complexity i r:ℝ))/Real.sqrt (complexity i r:ℝ)) := by
  obtain ⟨C,c,v₀,hC,hc,hv₀,g₀,n₀,hbound⟩ :=
    super_positive_genus_allocation_proved P M hM
  let s : ℝ := v₀/2
  have hs : 0 < s := by dsimp [s];positivity
  let u₀ : ℝ := min 1 (v₀/(4*Real.pi))
  have hu₀ : 0 < u₀ := lt_min (by norm_num) (div_pos hv₀ (by positivity))
  let D : ℝ := C*(2*Real.pi/s)^2
  have hD : 0 < D := by dsimp [D];positivity
  refine ⟨D,c,u₀,hD,hc,hu₀,min_le_left _ _,max 2 g₀,max 2 n₀,
    le_max_left _ _,le_max_left _ _,?_⟩
  intro g n hg hn hng i j r hi hj hr he hord u hu
  have hunonneg : 0 ≤ u := hu.1
  have hgn : g₀ ≤ g := (le_max_right _ _).trans hg
  have hnn : n₀ ≤ n := (le_max_right _ _).trans hn
  have huv : 2*Real.pi*u+s ≤ v₀ := by
    have hu' : u ≤ v₀/(4*Real.pi) := hu.2.trans (min_le_right _ _)
    have hb := (le_div_iff₀ (by positivity : 0 < 4*Real.pi)).mp hu'
    dsimp [s]
    nlinarith
  have ht := hbound g n hgn hnn hng i j r hi hj hr he hord
    (2*Real.pi*u+s) ⟨by positivity,huv⟩
  have hp : (2*Real.pi*u/s)^(2*r) = ((2*Real.pi/s)^2*u^2)^r := by
    rw [pow_mul]
    congr 1
    ring
  have hprod : ((2*Real.pi/s)^2*u^2)^r*C^r=(D*u^2)^r := by
    rw [←mul_pow]
    dsimp [D]
    congr 1
    ring
  calc
    _ ≤ (2*Real.pi*u/s)^(2*r)/(r.factorial:ℝ) *
        (Real.exp ((2*Real.pi*u+s)*(complexity i r:ℝ))*
          tiltedGenusAllocation P g n i j r (2*Real.pi*u+s)) :=
      positive_genus_integral_le_tilt P g n i j r (by omega) hr u s hu.1 hs
    _ ≤ (2*Real.pi*u/s)^(2*r)/(r.factorial:ℝ) *
        (C^r/(g:ℝ)*Real.exp (-c*(complexity i r:ℝ))/Real.sqrt (complexity i r:ℝ)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by
      rw [hp]
      calc
        _ = (((2*Real.pi/s)^2*u^2)^r*C^r)/(r.factorial:ℝ)/(g:ℝ)*
            (Real.exp (-c*(complexity i r:ℝ))/Real.sqrt (complexity i r:ℝ)) := by ring
        _ = _ := by rw [hprod]

end WP.V5.CompetingCuts
