import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwapRoot

/-! The operation exchanging the two endpoints is injective on the
original plane trees whose roots have a single corner. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {m : ℕ} {hm : 0 < m} {p q t : PlaneLabelledTree m}

theorem Swaps.unique (h : Swaps hm p q) (g : Swaps hm p t)
    (hs : Solo (originalPlaneLabelledTreeContour hm t)) : q = t := by
  obtain ⟨e, φ, h₁, h₂, h₃⟩ := h
  obtain ⟨f, ψ, h₄, h₅, h₆⟩ := g
  apply eq_of_alignment hm q t (h₁.symm.trans h₄) hs
  · rw [Equiv.trans_apply, ← h₃, Equiv.symm_apply_apply, h₆]
  · rw [Equiv.trans_apply, ← h₂, Equiv.symm_apply_apply, h₅]

theorem tree_solo (hm : 0 < m) {q : PlaneLabelledTree m}
    (h : ∃ u, originalPlaneSpatialTree q = .node 1 u .nil) :
    Solo (originalPlaneLabelledTreeContour hm q) := by
  obtain ⟨u, hu⟩ := h
  apply (tracks_contour hm q).single hu
  rw [original_size]
  exact originalPlaneSpatialContour_duration q

def Reversal (v u : Forest) : Prop :=
  ∃ (m : ℕ) (hm : 0 < m) (q t : PlaneLabelledTree m), v = originalPlaneSpatialTree q ∧
    u = originalPlaneSpatialTree t ∧ Swaps hm q t ∧ Solo (originalPlaneLabelledTreeContour hm t)

theorem Reversal.size {v u : Forest} (h : Reversal v u) : v.numNodes = u.numNodes := by
  obtain ⟨_, _, _, _, rfl, rfl, _⟩ := h
  rw [original_size, original_size]

theorem Reversal.unique {v u u' : Forest} (h : Reversal v u) (g : Reversal v u') : u = u' := by
  obtain ⟨m, hm, q, t, rfl, rfl, h₁, _⟩ := h
  obtain ⟨n, hn, q', t', he, rfl, h₂, hs⟩ := g
  have hg : (⟨m, q⟩ : Σ n, PlaneLabelledTree n) = ⟨n, q'⟩ := originalForest_inj he
  cases hg
  rw [h₁.unique h₂ hs]

theorem exists_reversal {u : Forest} (h : ∃ t, u = .node 1 t .nil) :
    ∃ v, Reversal v u := by
  obtain ⟨⟨m, t⟩, he⟩ := originalForest_surj u
  change originalPlaneSpatialTree t = u at he
  subst u
  have hm : 0 < m := by
    obtain ⟨w, hw⟩ := h
    rw [← original_size t, hw, BinaryTree.numNodes]
    omega
  obtain ⟨q, hq⟩ := exists_swap hm t
  exact ⟨originalPlaneSpatialTree q, m, hm, q, t, rfl, rfl, hq, tree_solo hm h⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
