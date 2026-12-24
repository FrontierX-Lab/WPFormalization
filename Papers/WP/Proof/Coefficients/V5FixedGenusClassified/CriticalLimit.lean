import Papers.WP.Proof.Coefficients.V5FixedGenusClassified.Allocations
import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.StableFiniteLimit

/-! Fixed-genus summation over the actual stable exterior allocations in U.2. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Filter Set
open scoped Topology BigOperators
universe u v

namespace WP.V5.FixedGenusClassified
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.StableGenusGamma WP.V5.FixedGenusConvolution

/-- Every actual stable genus allocation contributes its own positive
fixed-genus constants. Its total critical exponent is independent of the
allocation, so the original classified graph series has their exact sum
as its leading coefficient. Empty allocation families give limit zero. -/
theorem actual_classified_critical_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b w N : ℕ) (hw : 0 < w) (q : Fin b → ℕ) (p : Fin w → ℕ)
    (hq : ∀ i, 1 ≤ q i) (hq2 : ∀ i, q i ≤ 2) (hp : ∀ i, 1 ≤ p i) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    let I := {j : Fin w → Fin (N+1) // j ∈ stableGenusAllocations w N p}
    let A := (5*(N:ℝ)-5*w)/2 + ∑ i, (p i:ℝ)
    ∃ B : I → Fin w → ℝ, (∀ a i, 0 < B a i) ∧
      ∀ (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
        (∀ i j, Lc i j ∈ Icc (0:ℝ) L₀) → (∀ i j, Ls i j ∈ Icc (0:ℝ) L₀) →
        Tendsto (fun n : ℕ => PowerSeries.coeff n (classifiedGraphSeries P G b w N q p Lc Ls)*
          xCritical^n/(n:ℝ)^(A-1)) atTop
          (𝓝 ((∑ a : I, (∏ i, ((∏ j, boundaryFactor y₀ (Ls i j))*(B a i/xCritical^(p i)))*
            Real.Gamma ((5*(a.val i:ℝ)-5)/2+p i))/Real.Gamma A) *
            (∏ i, singleBoundaryValue P G 0 (q i) (Lc i) xCritical))) := by
  classical
  dsimp only
  let I := {j : Fin w → Fin (N+1) // j ∈ stableGenusAllocations w N p}
  let A := (5*(N:ℝ)-5*w)/2 + ∑ i, (p i:ℝ)
  have hFamily (a : I) := actual_mixed_boundary_product_critical_limit P G hw (fun i => (a.val i:ℕ)) p
    ((mem_stableGenusAllocations w N p a.val).mp a.property).2 hp q hq hq2 L₀ hL₀
  have hChoose (a : I) := (hFamily a).2
  choose B hB hExtra using hChoose
  refine ⟨B,hB,?_⟩
  intro Lc Ls hLc hLs
  let C := capProductSeries P G b q Lc
  let F := fun a : I => C * ∏ i, boundarySeries P G (a.val i) (p i) (Ls i)
  let U := fun a : I => (∏ i, ((∏ j, boundaryFactor y₀ (Ls i j))*(B a i/xCritical^(p i)))*
    Real.Gamma ((5*(a.val i:ℝ)-5)/2+p i))/Real.Gamma A
  let V := ∏ i, singleBoundaryValue P G 0 (q i) (Lc i) xCritical
  have hlim (a : I) : Tendsto (fun n : ℕ => PowerSeries.coeff n (F a)*xCritical^n/(n:ℝ)^(A-1))
      atTop (𝓝 (U a*V)) := by
    obtain ⟨M,_hM,hW⟩ := hExtra a
    have h := (hW Ls Lc hLs hLc).2.2
    rw [stable_allocation_power_identity w N p a.val a.property] at h
    simpa only [F,C,A,U,V,mul_comm C] using h
  have h := tendsto_finsetSum (Finset.univ : Finset I) (fun a _ => hlim a)
  rw [← Finset.sum_mul] at h
  have hExp : classifiedGraphSeries P G b w N q p Lc Ls = ∑ a : I, F a := by
    unfold classifiedGraphSeries
    rw [stable_boundary_series_literal, Finset.mul_sum]
    exact (Finset.sum_coe_sort (stableGenusAllocations w N p)
      (fun a => C * ∏i, boundarySeries P G (a i) (p i) (Ls i))).symm
  apply h.congr
  intro n
  rw [hExp,map_sum,Finset.sum_mul,Finset.sum_div]

end WP.V5.FixedGenusClassified
