import Papers.WP.Proof.External.Classical.ActualCohomologyIntegralRelabelling

/-! Geometric input for relabelling consists of oriented coordinate permutations
and isomorphisms of the pulled-back marked frames, before taking any Chern class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.External.TopPairing

open WP.Geometry.Cohomology
variable {g n : ℕ}

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the quotient ring for the given closed representatives.
set_option maxHeartbeats 1600000 in
-- The same top summand is used by the representative and the quotient integration.
def MarkedChartRelabelling (D : DMClasses.{0} g n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ (ι A : Type) (_ : Fintype ι)
    (C : OpenSmoothChartArrows ι A (RealChartPoint (2 * dimension g n)))
    (P : OpenAtlasIntegralCutoff C) (G : ι → Type) (_ : ∀ i, Fintype (G i))
    (hS : C.exactForms (2 * dimension g n) ≤
      LinearMap.ker ((P.topIntegral G).comp (C.closedForms (2 * dimension g n)).subtype))
    (κ w : C.evenClass 1) (hw : w = (2 * Real.pi ^ 2) • κ)
    (M : Fin n → OpenComplexLineFrames C) (J : ∀ i, OpenComplexLineConnection C (M i))
    (F : OpenSmoothChartMap C C),
    D = C.actualDMClasses (P.cohomologyTopIntegral G hS) κ w
      (fun i => (J i).firstChernQuotient) hw ∧
    F.OrientedChartPermutation P G ∧
    ∀ i, Nonempty (OpenComplexLineFrameIso (F.pullbackLineFrames (M i)) (M (σ i)))

set_option synthInstance.maxHeartbeats 160000 in
-- The equality is in the actual ring with its quotient multiplication.
set_option maxHeartbeats 3200000 in
-- Use the graded ring pullback on all components, not only the one of top degree.
theorem MarkedChartRelabelling.pullback {D : DMClasses.{0} g n} {σ : Equiv.Perm (Fin n)}
    (h : MarkedChartRelabelling D σ) :
    ∃ f : D.Carrier →+* D.Carrier, (∀ a, D.integral (f a) = D.integral a) ∧
      ∀ i, f (D.psi i) = D.psi (σ i) := by
  obtain ⟨ι, A, _, C, P, G, _, hS, κ, w, hw, M, J, F, e, ho, hM⟩ := h
  subst D
  refine ⟨F.evenRingPullback, F.integral_relabel P G hS ho, ?_⟩
  intro i
  obtain ⟨Q⟩ := hM i
  refine (F.evenRingPullback_of 1 (J i).firstChernQuotient).trans ?_
  apply congrArg (DirectSum.of C.evenClass 1)
  exact (F.firstChernQuotient_pullback (J i)).trans
    (Q.firstChernQuotient_eq (F.pullbackLineConnection (J i)) (J (σ i)))

end WP.External.TopPairing
