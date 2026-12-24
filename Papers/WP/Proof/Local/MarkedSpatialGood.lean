import Papers.WP.Proof.Local.MarkedSpatialScale

/-! A uniform estimate outside a vanishing exceptional set for all rank lists up
to a diffusive depth and all bounded fourth-root scaled linear tests. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open OrdinarySpatialCylinder

def exceptional (K : ℝ) (N D : ℕ) : Set (List (ℕ × ℕ)) :=
  ⋃ r ∈ ({1,2,3} : Finset ℕ), badPrefix r D (coeff K r * (N : ℝ) ^ ((9:ℝ)/32))

theorem exceptional_vanishes (K : ℝ) (hK : 0 ≤ K)
    (D : ℕ → ℕ) (hD : ∀ᶠ N in atTop, (D N : ℝ) ≤ K * Real.sqrt N) :
    Tendsto (fun N => (ChildLaw.conditionedChild N).real
      (ordinaryMarkedWordReadout ⁻¹' exceptional K N (D N))) atTop (𝓝 0) := by
  let T (N r : ℕ) :=
    ordinaryMarkedWordReadout ⁻¹' badPrefix r (D N) (coeff K r * (N : ℝ) ^ ((9:ℝ)/32))
  let S : Finset ℕ := {1,2,3}
  have hh : Tendsto
      (fun N => ∑ r ∈ S, (ChildLaw.conditionedChild N).real (T N r)) atTop (𝓝 0) := by
    simpa [T, coeff] using tendsto_finsetSum S
      (fun r _ => fixed_prefix_vanishes r K hK D hD)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  let := ChildLaw.conditionedChild_probability N hn
  simp only [exceptional,preimage_iUnion]
  exact measureReal_biUnion_finset_le S (T N)

theorem scaleRoot_space (N : ℕ) :
    (scaleRoot N) ^ 16 = (N : ℝ) ^ ((1:ℝ)/4) := by
  rw [scaleRoot_pow]
  norm_num

theorem projection_uniform (J : Type) [Fintype J] (K L : ℝ) (hK : 0 ≤ K)
    (D : ℕ → ℕ) (hD : ∀ᶠ N in atTop, (D N : ℝ) ≤ K * Real.sqrt N) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ s : MarkedSpatialShape,
      originalOrdinaryMarkedWordLaw {s.code} ≠ 0 →
      s.code ∉ exceptional K N (D N) →
      ∀ b : J → ℝ, normSum b ≤ L / (N : ℝ) ^ ((1:ℝ)/4) →
      ∀ p : J → List ℕ, (∀ j, p j ∈ s.cylinder.rankPaths) →
      (∀ j, (p j).length ≤ D N) →
      ‖s.mean (markedPathTest b p) [] -
        (Real.exp (-(quadratic b (sharedKernel p) / 2)) : ℂ)‖ < ε := by
  filter_upwards [hD, scaleRoot_limit.eventually_ge_atTop 1,
    ((pairScale_limit K L).comp scaleRoot_limit).eventually (gt_mem_nhds zero_lt_one),
    ((projectionScale_limit (Fintype.card J) K L).comp scaleRoot_limit).eventually
      (gt_mem_nhds hε)] with N hd hN h₁ h₂
  intro s hs he b hb p hp hd'
  rw [← scaleRoot_height] at hd
  rw [← scaleRoot_space] at hb
  refine lt_of_le_of_lt (scaled_error p hK hN hb hd hs hp hd' ?_ h₁.le) h₂
  intro r hr
  rw [scaleRoot_error]
  exact fun h => he (mem_iUnion₂.mpr ⟨r,hr,h⟩)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
