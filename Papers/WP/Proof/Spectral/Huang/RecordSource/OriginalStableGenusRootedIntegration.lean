import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalStableGenusTorus
import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalOrbitalAssembly

/-! Rooted integration at stable signatures with at least three punctures. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral
open WP.External Finset MeasureTheory Set
open scoped Classical BigOperators ENNReal

universe u v w z

/-- The unpunctured one-holed tori among the actual exterior components.
Other genus-one components retain the usual boundary-volume factors. -/
def ComplementaryAllocation.uncuspedTori {k g n h a : ℕ} {p : CarrierPattern k}
    (q : ComplementaryAllocation p g n h a) : Finset p.Block :=
  univ.filter (fun B => q.genus B = 1 ∧ q.cusps B = 0 ∧ B.val.card = 1)

private theorem torus_volume_of_signature {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (i j : ℕ) (hi : i = 1) (hj : j = 1) (L : Fin j → ℝ) (hL : ∀ t, 0 ≤ L t) :
    wpVolume G i j L = (4 * Real.pi ^ 2 + (∑ t, L t) ^ 2) / 48 := by
  subst i
  subst j
  rw [Fin.sum_univ_one, original_one_holed_torus_orbifold_volume G L hL]

/-- The normalization occurs inside the volumes of the actual exterior
components, once for each unpunctured one-holed torus. The root, label
allocation and physical boundary vector are left in the original formula. -/
theorem labeled_boundary_weight_torus_halves {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {k g n h a : ℕ} {p : CarrierPattern k}
    (q : ComplementaryAllocation p g n h a) (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    labeledBoundaryWeight G q x =
      (1 / 2 : ℝ) ^ q.uncuspedTori.card *
        (((n.factorial : ℝ) / ((a.factorial : ℝ) * ∏ B : p.Block, (q.cusps B).factorial)) *
         (wpVolume G h (a + k) (carrierBoundaryLengths a x) *
          ∏ B : p.Block, if B ∈ q.uncuspedTori then
            (4 * Real.pi ^ 2 + (∑ t, complementaryBoundaryLengths q B x t) ^ 2) / 24
          else wpVolume G (q.genus B) (q.cusps B + B.val.card)
            (complementaryBoundaryLengths q B x)) / cuspVolume G g n) := by
  let F (B : p.Block) := wpVolume G (q.genus B) (q.cusps B + B.val.card)
      (complementaryBoundaryLengths q B x)
  let W (B : p.Block) :=
    if B ∈ q.uncuspedTori then
      (4 * Real.pi ^ 2 + (∑ t, complementaryBoundaryLengths q B x t) ^ 2) / 24 else F B
  let c (B : p.Block) : ℝ := if B ∈ q.uncuspedTori then 1 / 2 else 1
  have hF (B : p.Block) : F B = c B * W B := by
    by_cases hB : B ∈ q.uncuspedTori
    · obtain ⟨hg, hc, hj⟩ := (mem_filter.mp hB).2
      have hL (t) : 0 ≤ complementaryBoundaryLengths q B x t := by
        refine Fin.addCases ?_ ?_ t
        · intro i
          simp [complementaryBoundaryLengths]
        · intro i
          simpa [complementaryBoundaryLengths] using hx (B.val.orderEmbOfFin rfl i)
      have hcount : q.cusps B + B.val.card = 1 := by omega
      simp only [c, W, ite_eq_left hB, F]
      rw [torus_volume_of_signature G _ _ hg hcount _ hL]
      ring
    · simp [c, W, hB]
  have hc : (∏ B : p.Block, c B) = (1 / 2 : ℝ) ^ q.uncuspedTori.card := by
    have ht : (univ.filter fun B : p.Block => B ∈ q.uncuspedTori) = q.uncuspedTori := by
      ext B
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨Finset.mem_univ B, h⟩⟩
    simp only [c]
    rw [prod_ite, ht]
    simp only [prod_const, one_pow, mul_one]
  have hp : (∏ B : p.Block, F B) =
      (1 / 2 : ℝ) ^ q.uncuspedTori.card * ∏ B : p.Block, W B := by
    rw [show (∏ B : p.Block, F B) = ∏ B : p.Block, c B * W B from
      prod_congr rfl (fun B _ => hF B), prod_mul_distrib, hc]
  unfold labeledBoundaryWeight
  change _ * (wpVolume G h (a + k) (carrierBoundaryLengths a x) * (∏ B : p.Block, F B)) /
    cuspVolume G g n = _ * (_ * (_ * (∏ B : p.Block, W B)) / _)
  rw [hp]
  ring

end WP.V5.Spectral
