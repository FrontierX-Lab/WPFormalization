import Papers.WP.Proof.Local.FiniteFactorial.FactorialTV
import Papers.WP.Proof.Local.FullWindowProjective.TVLimits

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Filter
open scoped BigOperators Topology
universe u
namespace WP.V5.Local.FactorialGroup
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.V5.Local.Factorial.ExpectedProof
open WP.V5.Local.WindowProjective
variable {α : Type u} [MeasurableSpace α] [StandardBorelSpace α]

/-- Finite-order factorial Cauchy estimates imply configuration-law Cauchy,
WITHOUT assuming or asking for an already existing configuration limit law. -/
theorem factorial_cauchy_implies_law_cauchy (ν : ℕ → Measure (Configuration α))
    (hν : ∀ k, IsProbabilityMeasure (ν k)) (M : ℕ)
    (hM : ∀ k, ∀ᵐ q ∂ν k, q.atoms.card ≤ M)
    (hF : ∀ j ∈ Finset.Icc 1 M, ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ k l : ℕ, K≤k → K≤l →
      totalVariationDistance (expectedFactorialMeasure (ν k) j) (expectedFactorialMeasure (ν l) j)<ε) :
    ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ k l : ℕ, K≤k → K≤l →
      totalVariationDistance (ν k) (ν l)<ε := by
  classical
  let (k : ℕ) : IsProbabilityMeasure (ν k) := hν k
  intro ε hε
  let I := Finset.Icc 1 M
  let w : ℕ → ℝ := fun j => (j.factorial : ℝ)⁻¹*(2*(2 : ℝ)^j)
  let C : ℝ := ∑ j ∈ I,w j
  have hw (j : ℕ) : 0≤w j := by dsimp [w];positivity
  have hC : 0≤C := Finset.sum_nonneg fun j _ => hw j
  have hp : 0<C+1 := by linarith
  let δ : ℝ := ε/(C+1)
  have hδ : 0<δ := div_pos hε hp
  choose K hK using fun j : I => hF j.val j.property δ hδ
  let K₀ := Finset.univ.sup K
  refine ⟨K₀,?_⟩
  intro k l hk hl
  have hb (j : ℕ) (hj : j∈I) :
      totalVariationDistance (expectedFactorialMeasure (ν k) j) (expectedFactorialMeasure (ν l) j)≤δ := by
    have hm : K ⟨j,hj⟩ ≤ K₀ := Finset.le_sup (f:=K) (Finset.mem_univ _)
    exact le_of_lt (hK ⟨j,hj⟩ k l (hm.trans hk) (hm.trans hl))
  have hs : totalVariationDistance (ν k) (ν l)≤C*δ := by
    calc
      _ ≤ ∑ j ∈ I,w j*totalVariationDistance
          (expectedFactorialMeasure (ν k) j) (expectedFactorialMeasure (ν l) j) :=
        factorial_tv_bound (ν k) (ν l) M (hM k) (hM l)
      _ ≤ ∑ j ∈ I,w j*δ := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hb j hj) (hw j)
      _ = C*δ := (Finset.sum_mul I w δ).symm
  apply hs.trans_lt
  change C*(ε/(C+1))<ε
  rw [←mul_div_assoc]
  exact (div_lt_iff₀ hp).mpr (by nlinarith)

/-- The limiting factorial measures may be given directly: finite-factorial
TV convergence supplies the required Cauchy input without a point-process law. -/
theorem factorial_limits_imply_law_cauchy (ν : ℕ → Measure (Configuration α))
    (hν : ∀ k, IsProbabilityMeasure (ν k)) (M : ℕ)
    (hM : ∀ k, ∀ᵐ q ∂ν k, q.atoms.card ≤ M)
    (β : (j : ℕ) → Measure (Fin j → α))
    (hβ : ∀ j ∈ Finset.Icc 1 M, IsFiniteMeasure (β j))
    (hF : ∀ j ∈ Finset.Icc 1 M, Tendsto (fun k => totalVariationDistance
      (expectedFactorialMeasure (ν k) j) (β j)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ k l : ℕ, K≤k → K≤l →
      totalVariationDistance (ν k) (ν l)<ε := by
  let (k : ℕ) : IsProbabilityMeasure (ν k) := hν k
  apply factorial_cauchy_implies_law_cauchy ν hν M hM
  intro j hj ε hε
  let : IsFiniteMeasure (β j) := hβ j hj
  let (k : ℕ) : IsFiniteMeasure (expectedFactorialMeasure (ν k) j) :=
    expectedFactorialMeasure_finite (ν k) M (hM k) j
  have he := (tendsto_order.mp (hF j hj)).2 (ε/2) (by linarith)
  obtain ⟨K,hK⟩ := eventually_atTop.mp he
  refine ⟨K,fun k l hk hl => ?_⟩
  have hb := event_tv_triangle (expectedFactorialMeasure (ν k) j) (β j)
    (expectedFactorialMeasure (ν l) j)
  rw [event_tv_symm (β j)] at hb
  exact hb.trans_lt (by linarith [hK k hk,hK l hl])
end WP.V5.Local.FactorialGroup
