import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualOrderedCoefficients
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualSaddleAllocation

/-! The ordered numerator of R.5 on the identical actual cut as R.4 and R.8. -/
noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology BigOperators Classical
universe u v w z

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H)

/-- The exact zero-boundary labelled-cusp allocation factor attached to a
marked side of the original physical cut. Both exterior degrees and genera
come from the same indexed complement on that cut. -/
def actualOrderedCutZeroVolumeFactor {g n r : ℕ} (o : T.Orbit g n r)
    (c : Fin (T.cut o).components) (θ : ℝ) : ℝ :=
  let D := T.cut o
  actualOrderedPenaltyZeroVolumeFactor P G g n (D.genus c) (planarOneBoundary D c).card
    (planarTwoBoundaries D c).card (positiveComplement D c).card (complementDegree D c) (complementGenus D c) θ

/-- The original rooted cut's ordered zero-boundary volume factor is
exactly the coefficient numerator with the R.5 cusp-label and truncation
normalization. -/
theorem actual_ordered_cut_zero_volume_factor_eq {g n r : ℕ} (o : T.Orbit g n r)
    (c : Fin (T.cut o).components) (hg : Stable g n) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hRoot : ∀ e : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (e,b)=c) (θ : ℝ) :
    let D := T.cut o
    actualOrderedCutZeroVolumeFactor T o c θ = allocationCoefficientFactor P g n (D.genus c)
      (planarOneBoundary D c).card (planarTwoBoundaries D c).card (positiveComplement D c).card
      (complementDegree D c) (complementGenus D c) θ := by
  dsimp only [actualOrderedCutZeroVolumeFactor]
  let D := T.cut o
  let I := positiveComplement D c
  let l := (planarOneBoundary D c).card
  let v₀ := (planarTwoBoundaries D c).card
  let p := complementDegree D c
  let q := complementGenus D c
  obtain ⟨hEdge,hGenus,_,_,_,_,_⟩ := actual_complement_euler T o c hr hRoot
  have hSum (f : Fin D.components → ℕ) :
      (∑ i : Fin I.card, f (I.equivFin.symm i).val) = ∑ j ∈ I, f j :=
    (Equiv.sum_comp I.equivFin.symm (fun j : I => f j.val)).trans (Finset.sum_coe_sort _ _)
  have hp : (∑ i, p i) = ∑ j ∈ I, CutGraphData.degree D j := hSum (CutGraphData.degree D)
  have hq : (∑ i, q i) = ∑ j ∈ I, D.genus j := hSum D.genus
  have he : r=l+2*v₀+∑ i,p i := by rw [hp]; exact hEdge
  have hEuler : g+l+v₀+I.card = D.genus c+(∑ i,q i)+(l+2*v₀+∑ i,p i) := by
    rw [hq,←he]
    have hh : g+(l+v₀+I.card)=D.genus c+(∑ j ∈ I,D.genus j)+r := hGenus
    omega
  have hDeg (i : Fin I.card) : 1 ≤ p i := CutGraphData.degree_pos D hr (T.cut_connected o) _
  exact actual_ordered_penalty_zero_volume_factor_eq P G g n (D.genus c) l v₀ I.card p q θ
    hn hg (he ▸ hr) hDeg hEuler

/-- The analytic R.8 estimate consumes the actual ordered R.5 factor on
the same cut. It leaves the mapping-class stabilizer comparison separate. -/
theorem actual_ordered_cut_zero_volume_saddle_bound :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ g₀ : ℕ,
      ∀ g n r : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n → Stable g n → 1 ≤ n →
      ∀ (o : T.Orbit g n r) (c : Fin (T.cut o).components), 1 ≤ r →
      (∀ e : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (e,b)=c) →
      1 ≤ reducedCutComplexity (T.cut o) c →
      ∀ θ ∈ Icc (0:ℝ) 1,
        let D := T.cut o
        actualOrderedCutZeroVolumeFactor T o c θ ≤ C*allocationSaddleValue P g n (D.genus c)
          (planarOneBoundary D c).card (planarTwoBoundaries D c).card (positiveComplement D c).card
          (complementDegree D c) (complementGenus D c) θ := by
  obtain ⟨C,K,hC,hK,g₀,h⟩ := actual_complement_saddle_evaluation T
  refine ⟨C,K,hC,hK,g₀,?_⟩
  intro g n r hg hn hSt hn1 o c hr hRoot hcomp θ hθ
  rw [actual_ordered_cut_zero_volume_factor_eq T o c hSt hn1 hr hRoot θ]
  exact h g n r hg hn o c hr hRoot hcomp θ hθ

end WP.V5.DenseGeometry
