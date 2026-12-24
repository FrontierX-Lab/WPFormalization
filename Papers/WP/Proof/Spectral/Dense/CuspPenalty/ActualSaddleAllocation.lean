import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualComplementTopology
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EvaluationProof

/-! Append the saddle estimate to the actual rooted cut parameters of (R.4).
The positive complementary vertices are enumerated once, so genus and
boundary degree remain paired at every vertex. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.DenseGeometry

open WP.External WP.Critical Finset Set
open scoped BigOperators Classical

universe u v w z

variable {n r : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)

def complementDegree (i : Fin (positiveComplement D c).card) : ℕ :=
  CutGraphData.degree D ((positiveComplement D c).equivFin.symm i).val

def complementGenus (i : Fin (positiveComplement D c).card) : ℕ :=
  D.genus ((positiveComplement D c).equivFin.symm i).val

private theorem sum_complement {M : Type*} [AddCommMonoid M] (f : Fin D.components → M) :
    (∑ i : Fin (positiveComplement D c).card, f ((positiveComplement D c).equivFin.symm i).val) =
      ∑ j ∈ positiveComplement D c, f j := by
  exact (Equiv.sum_comp (positiveComplement D c).equivFin.symm
    (fun j : positiveComplement D c => f j.val)).trans (Finset.sum_coe_sort _ _)

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H)

/-- The quantitative saddle comparison (R.8) with the genuine complement
types of the cut and the original ordered-presentation divisor. -/
theorem actual_complement_saddle_evaluation :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ g₀ : ℕ,
      ∀ g n r : ℕ, g₀ ≤ g → K * (g : ℝ) ≤ n →
      ∀ (o : T.Orbit g n r) (c : Fin (T.cut o).components), 1 ≤ r →
      (∀ e : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (e,b) = c) →
      1 ≤ reducedCutComplexity (T.cut o) c →
      ∀ θ ∈ Icc (0 : ℝ) 1,
        let D := T.cut o
        let l := (planarOneBoundary D c).card
        let v := (planarTwoBoundaries D c).card
        let w := (positiveComplement D c).card
        allocationCoefficientFactor P g n (D.genus c) l v w
          (complementDegree D c) (complementGenus D c) θ ≤
          C * allocationSaddleValue P g n (D.genus c) l v w
            (complementDegree D c) (complementGenus D c) θ := by
  obtain ⟨C,K,hC,hK,g₀,hsaddle⟩ := cusp_penalty_evaluation_proved P
  refine ⟨C,K,hC,hK,g₀,?_⟩
  intro g n r hg hn o c hr hroot hd θ hθ
  dsimp only
  let D := T.cut o
  let l := (planarOneBoundary D c).card
  let v := (planarTwoBoundaries D c).card
  let I := positiveComplement D c
  let p := complementDegree D c
  let q := complementGenus D c
  obtain ⟨hEdge, hGenus, _, _, hpos, _, _⟩ := actual_complement_euler T o c hr hroot
  have hp : ∑ i, p i = ∑ j ∈ I, CutGraphData.degree D j :=
    sum_complement D c (CutGraphData.degree D)
  have hq : ∑ i, q i = ∑ j ∈ I, D.genus j :=
    sum_complement D c D.genus
  have he : r = l + 2 * v + ∑ i, p i := by rw [hp]; exact hEdge
  have hEuler : g + l + v + I.card = D.genus c + (∑ i, q i) + (l + 2 * v + ∑ i, p i) := by
    rw [hq, ← he]
    have hEq : g + (l + v + I.card) = D.genus c + (∑ j ∈ I, D.genus j) + r := hGenus
    omega
  have hLocal (i : Fin I.card) : 1 ≤ p i ∧ 1 ≤ WP.complexity (q i) (p i) := by
    let j : I := I.equivFin.symm i
    have hP := hpos j.val j.property
    have hG : 1 ≤ CutGraphData.degree D j.val := CutGraphData.degree_pos D hr (T.cut_connected o) _
    change 1 ≤ CutGraphData.degree D j.val ∧ 1 ≤ WP.complexity (D.genus j.val) (CutGraphData.degree D j.val)
    refine ⟨hG,?_⟩
    change (1 : ℤ) ≤ 2 * (D.genus j.val : ℤ) - 2 + CutGraphData.degree D j.val at hP
    unfold WP.complexity
    omega
  have hCentr : 1 ≤ WP.complexity (D.genus c) (l + 2 * v + ∑ i, p i) := by
    have hd0 : 1 ≤ WP.complexity (D.genus c) (CutGraphData.degree D c) := by
      change (1 : ℤ) ≤ 2 * (D.genus c : ℤ) - 2 + CutGraphData.degree D c at hd
      unfold WP.complexity
      omega
    exact (congrArg (fun b : ℕ => 1 ≤ WP.complexity (D.genus c) b)
      ((degree_of_one_incidence D c hroot).trans he)).mp hd0
  exact hsaddle g n hg hn (D.genus c) l v I.card p q hLocal hCentr (he ▸ hr) hEuler θ hθ

end WP.V5.DenseGeometry
