import Papers.WP.Proof.Local.MarkedBlockSum

/-! Control all block increments with one high probability event. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem chain_amplitude {ε : ℝ} (hε : 0 < ε) {C : ℝ} (hc : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ C / A^24 * 2 ≤ ε := by
  let A := C * 2 / ε + 1
  have ha : 1 ≤ A := le_add_of_nonneg_left (by positivity)
  have hp : 0 < A := by linarith
  refine ⟨A, hp, ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have ht : C * 2 / ε ≤ A ^ 24 :=
    (le_add_of_nonneg_right zero_le_one).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ ha (by decide : 1 ≤ 24))
  exact (div_le_iff₀ hε).mp ht |>.trans_eq (mul_comm _ _)

theorem chainEvent_high (δ : ℝ) (hδ : 0 < δ) :
    ∃ (J : ℕ) (A : ℝ), 0 < A ∧ ∀ᶠ N in atTop, ∃ G : Set FiniteTree,
      ChildLaw.conditionedChild N Gᶜ ≤ ENNReal.ofReal δ ∧
      ∀ t ∈ G, N ≤ (ordinaryMarkedWordReadout t).length ∧
        (ordinaryMarkedWordReadout t).length ≤ J * 32 ^ meshDepth N ∧ t ∈ chainEvent N A := by
  have hε : 0 < δ/2 := by positivity
  obtain ⟨K,Q,L,hK,_,hL,h⟩ := validMesh_high _ hε
  have hc : 0 < meshConstant K Q L := pairConstant_pos _
  obtain ⟨A,ha,hh⟩ := chain_amplitude hε
    (show 0 ≤ blockCount Q * meshConstant K Q L by positivity)
  refine ⟨blockCount Q,A,ha,?_⟩
  filter_upwards [eventually_gt_atTop 0,h] with N hn he
  refine ⟨validMesh K Q L N ∩ chainEvent N A,?_,fun _ ht =>
    ⟨ht.1.2,length_bound ht.1,ht.2⟩⟩
  have h₂ := (chainEvent_tail (Q := Q) hK.le hL.le hn ha).trans (ENNReal.ofReal_le_ofReal hh)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add he h₂).trans ?_))
  · intro t ht
    by_cases hm : t ∈ validMesh K Q L N
    · exact Or.inr ⟨hm,fun hf => ht ⟨hm,hf⟩⟩
    exact Or.inl hm
  rw [← ENNReal.ofReal_add hε.le hε.le, add_halves]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
