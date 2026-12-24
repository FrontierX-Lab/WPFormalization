import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFlowDimension

/-! At the arrival of a record, the preceding darts of its incoming block
are exactly the wrapped edges that start at the preceding record level. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} {c : FiniteLabelledContour V n} {i j k : Fin n}

theorem earlier_rank (h : j < i) :
    incomingRank i j = (n : ℤ) + j.val - i.val := by
  have hv : (j.val : ℤ) - i.val = n + (j.val : ℤ) - i.val - n := by omega
  unfold incomingRank
  rw [hv, Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]

theorem later_rank (h : i < j) :
    incomingRank i j = (j.val : ℤ) - i.val := by
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem earlier_record (hj : first c j) (h : c.target j = some i) :
    k ∈ before c i j ↔ wrapped c k ∧ z c k = z c j := by
  obtain ⟨h₁, h₂⟩ := target_first hj h
  rw [mem_before, earlier_rank h₁]
  constructor
  · rintro ⟨hk, he⟩
    have h₃ := target_level h
    have h₄ := target_level hk
    have h₅ : z c k = z c j := by omega
    refine ⟨⟨i, hk, ?_⟩, h₅⟩
    rcases target_order hk with ⟨hl, _⟩ | ⟨hr, _⟩
    · rw [earlier_rank hl] at he
      exact (h₅.not_gt (hj k (by omega))).elim
    · exact hr
  · rintro ⟨⟨l, hl, he⟩, hz⟩
    have h₃ := target_level h
    have h₄ := target_level hl
    have hi := first_unique (target_first_wrap hl he) h₂ (by omega)
    subst l
    exact ⟨hl, by rw [later_rank he]; omega⟩

def layers (c : FiniteLabelledContour V n) (a : ℤ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => wrapped c i ∧ z c i ≤ a

theorem mem_layers {a : ℤ} :
    k ∈ layers c a ↔ wrapped c k ∧ z c k ≤ a := by
  classical
  simp [layers]

theorem layers_decompose (hj : first c j) (h : c.target j = some i) :
    layers c (z c j) = before c i j ∪ layers c (z c i) := by
  ext k
  rw [mem_layers, Finset.mem_union, earlier_record hj h, mem_layers]
  have := target_level h
  by_cases hw : wrapped c k <;> simp only [hw, true_and, false_and] <;> first | tauto | omega

theorem layers_disjoint (hj : first c j) (h : c.target j = some i) :
    Disjoint (before c i j) (layers c (z c i)) := by
  refine Finset.disjoint_left.mpr ?_
  intro k hk hl
  have he := ((earlier_record hj h).mp hk).2
  have hv := (mem_layers.mp hl).2
  have := target_level h
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
