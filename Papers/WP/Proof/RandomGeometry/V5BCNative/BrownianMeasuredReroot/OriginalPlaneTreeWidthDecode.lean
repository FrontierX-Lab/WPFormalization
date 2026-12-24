import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWindowMass

/-! The critical enumeration ranges over exactly the original labelled plane
trees, with no duplicated marks and no missing shape. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

private theorem attached (t : Forest) :
    ∃ (s : PlaneForest) (m : Fin s.numNodes → Fin 3), attachPlaneEdgeMarks s m = t := by
  induction t with
  | nil => exact ⟨.nil, fun _ => 0, rfl⟩
  | node a l r hl hr =>
    obtain ⟨u, f, rfl⟩ := hl
    obtain ⟨v, g, rfl⟩ := hr
    refine ⟨.node () u v, Fin.cons a (Fin.append f g), ?_⟩
    simp [attachPlaneEdgeMarks]

theorem originalForest_surj : Function.Surjective originalForest := by
  intro t
  obtain ⟨s, f, rfl⟩ := attached t
  have h : ∀ s : PlaneForest, ∀ f : Fin s.numNodes → Fin 3,
      ∃ q, originalForest q = attachPlaneEdgeMarks s f := by
    intro u
    obtain ⟨w, rfl⟩ : ∃ w : DyckWord, w.toTree = u :=
      ⟨DyckWord.ofTree u, DyckWord.toTree_ofTree u⟩
    intro g
    exact ⟨⟨_, (⟨w, (DyckWord.numNodes_toTree w).symm⟩, g)⟩, rfl⟩
  exact h s f

def originalEquiv : (Σ n, PlaneLabelledTree n) ≃ Forest :=
  Equiv.ofBijective originalForest ⟨originalForest_inj, originalForest_surj⟩

theorem originalEquiv_nodes (p : Σ n, PlaneLabelledTree n) :
    (originalEquiv p).numNodes = p.1 := original_size p.2

theorem originalEquiv_apply (p : Σ n, PlaneLabelledTree n) :
    originalEquiv p = originalPlaneSpatialTree p.2 := rfl

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
