import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedDevelopingAreaTotalLimit
import Mathlib.Order.Disjointed
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! Finite chart covers suffice for the total limit because convergence
holds on each measurable subpiece of a compact chart piece. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Set Filter MeasureTheory
open scoped Topology

/-- Convergence on every measurable subpiece of each member of a finite
chart cover of the complement of the mark implies convergence of total area. -/
theorem actualWPClosedDevelopingAreaTotalLimit_of_finite_cover
    {X H : Type*} [MeasurableSpace X]
    (μ : H → Measure X) (μ₀ : Measure X) [IsFiniteMeasure μ₀]
    [∀ t, IsFiniteMeasure (μ t)] (l : Filter H)
    (hCoverData : ∀ ε : ℝ, 0 < ε →
      ∃ R : Set X, MeasurableSet R ∧ (μ₀ R).toReal < ε ∧
        (∀ᶠ t in l, ((μ t) R).toReal < ε) ∧
        ∃ n : ℕ, ∃ K : Fin n → Set X, (∀ i, MeasurableSet (K i)) ∧
          Rᶜ ⊆ ⋃ i, K i ∧
          ∀ i B, MeasurableSet B → B ⊆ K i →
            Tendsto (fun t => ((μ t) B).toReal) l (𝓝 (μ₀ B).toReal)) :
    Tendsto (fun t => ((μ t) univ).toReal) l (𝓝 (μ₀ univ).toReal) := by
  apply actualWPClosedDevelopingAreaTotalLimit_of_finite_partition μ μ₀ l
  intro ε hε
  obtain ⟨R, hR, hR₀, hRₚ, n, K, hK, hCover, hLimit⟩ := hCoverData ε hε
  let S (i : Fin n) := Rᶜ ∩ disjointed K i
  have hSub (i : Fin n) : S i ⊆ K i :=
    inter_subset_right.trans (disjointed_subset K i)
  have hS (i : Fin n) : MeasurableSet (S i) := by
    apply hR.compl.inter
    rw [disjointed_eq_inter_compl]
    exact (hK i).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hK j).compl)
  have hDisj : Pairwise (fun i j => Disjoint (S i) (S j)) :=
    fun _ _ hij => (disjoint_disjointed K hij).mono inter_subset_right inter_subset_right
  have hUnion : Rᶜ = ⋃ i, S i := by
    change Rᶜ = ⋃ i, Rᶜ ∩ disjointed K i
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.mpr hCover]
  exact ⟨R, hR, hR₀, hRₚ, n, S, hS, hDisj, hUnion, fun i => hLimit i (S i) (hS i) (hSub i)⟩

end WP.V5.GenuineChildCut
