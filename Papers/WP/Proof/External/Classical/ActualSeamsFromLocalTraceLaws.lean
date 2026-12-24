import Papers.WP.Proof.External.Classical.ActualTorusGapByTraceSquaring

/-! Local trace data on the cosets of the actual stabilizers suffice for the
two orbit partitions. The four-point labels remain separate. -/

noncomputable section
set_option autoImplicit false

namespace WP.External.TopPairing

open WP.V5.GenuineChildCut WP.V5.GenuineChildCut.FourCusp MeasureTheory

variable {K X Q : Type} [Group K] [Countable K] [MulAction K X] [MeasurableSpace X]
    [MeasurableSpace Q] {μ : Measure X} {ν : Measure Q}

def seamLength {H : Subgroup K} {m : ℕ} (C : SeamChart μ H m)
    (p : X) (v : K ⧸ H) : ℝ :=
  (C.coord (v.out⁻¹ • p)).1

theorem oneHoledSeams_of_local_laws (A : SeamQuotient K μ ν)
    {H : Subgroup K} (C : SeamChart μ H 2) {N : K ⧸ H → K ⧸ H → Prop}
    {f : K ⧸ H → ℝ} (G : TraceNetwork N f)
    {a b c} (ht : Triangle N a b c) {L : ℝ} (hL : 0 ≤ L)
    (tri : ∀ p : X, ∀ {z x y}, Triangle N z x y →
      let t := fun v => physicalCuspTrace (seamLength C p v)
      t x ^ 2 + t y ^ 2 + t z ^ 2 - t x * t y * t z = 2 - physicalCuspTrace L)
    (opp : ∀ p : X, ∀ {z x y w}, Triangle N z x y → Triangle N w x y → z ≠ w →
      let t := fun v => physicalCuspTrace (seamLength C p v)
      t z + t w = t x * t y) :
    OneHoledSeams ν L := by
  refine ⟨K, X, inferInstance, inferInstance, inferInstance, inferInstance, μ, A, H, C, ?_⟩
  intro p
  exact OneBoundary.torus_gap_of_markoff G ht L hL (seamLength C p)
    (fun v => C.positive _) (tri p) (opp p)

/-- The three seam orbits are enumerated by the dependent sum over the
three partners of the distinguished boundary. -/
theorem fourMarkedSeams_of_local_laws (A : SeamQuotient K μ ν)
    (H : Fin 3 → Subgroup K) (C : ∀ i, SeamChart μ (H i) 1)
    {N : (Σ i, K ⧸ H i) → (Σ i, K ⧸ H i) → Prop}
    {f : (Σ i, K ⧸ H i) → ℝ} (G : TraceNetwork N f)
    {a b c} (ht : Triangle N a b c) {L : Fin 4 → ℝ} (hL : 0 ≤ L 0)
    (laws : ∀ p : X, FourBoundary.PhysicalLaws L Sigma.fst
      (fun v => seamLength (C v.1) p v.2) N) :
    FourMarkedSeams ν L := by
  refine ⟨K, X, inferInstance, inferInstance, inferInstance, inferInstance, μ, A, H, C, ?_⟩
  intro p
  have h := FourBoundary.physical_gap_tsum G (laws p) hL ht
  rw [ENNReal.tsum_sigma', tsum_fintype] at h
  exact h

end WP.External.TopPairing
