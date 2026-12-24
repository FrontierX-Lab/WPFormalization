import Papers.WP.Proof.External.Classical.ActualSeamNetworksFromCuspLifts

/-! Construct the measured low-dimensional inputs from local holonomies
on adjacent triangles. No series identities are required. -/

noncomputable section
set_option autoImplicit false

namespace WP.External.TopPairing

open WP.V5.GenuineChildCut WP.V5.GenuineChildCut.FourCusp MeasureTheory
variable {K X Q : Type} [Group K] [Countable K] [MulAction K X] [MeasurableSpace X]
    [MeasurableSpace Q] {μ : Measure X} {ν : Measure Q}

theorem oneHoledSeams_of_lifts (A : SeamQuotient K μ ν)
    {H : Subgroup K} (C : SeamChart μ H 2) {N : K ⧸ H → K ⧸ H → Prop}
    (I : SeamIncidence N) {a b c} (ht : Triangle N a b c) {L : ℝ} (hL : 0 ≤ L)
    {l₀ : K ⧸ H → ℝ} (p₀ : ∀ v, 0 < l₀ v)
    (cusp : torusLocalLifts 0 (fun v => physicalCuspTrace (l₀ v)) N)
    (lift : ∀ p : X, torusLocalLifts L (fun v => physicalCuspTrace (seamLength C p v)) N) :
    OneHoledSeams ν L := by
  have G := I.torus p₀ cusp
  apply oneHoledSeams_of_local_laws A C G ht hL
  · intro p z x y t
    exact torusLocalLifts.triangle G (lift p) t
  · intro p z x y w t u ne
    exact torusLocalLifts.flip (lift p) t u ne

theorem fourMarkedSeams_of_lifts (A : SeamQuotient K μ ν)
    (H : Fin 3 → Subgroup K) (C : ∀ i, SeamChart μ (H i) 1)
    {N : (Σ i, K ⧸ H i) → (Σ i, K ⧸ H i) → Prop}
    (I : SeamIncidence N) {a b c} (ht : Triangle N a b c) {L : Fin 4 → ℝ} (hL : 0 ≤ L 0)
    {l₀ : (Σ i, K ⧸ H i) → ℝ} (p₀ : ∀ v, 0 < l₀ v)
    (cusp : fourLocalLifts (fun _ => 0) Sigma.fst l₀ N)
    (lift : ∀ p : X, fourLocalLifts L Sigma.fst (fun v => seamLength (C v.1) p v.2) N) :
    FourMarkedSeams ν L := by
  have G := I.four p₀ cusp
  apply fourMarkedSeams_of_local_laws A H C G ht hL
  intro p
  exact fourLocalLifts.laws G (lift p) (fun v => (C v.1).positive _)

end WP.External.TopPairing
