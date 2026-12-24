import Papers.WP.Proof.Topology.ActualMarkedCutAreaEuler
import Papers.WP.Proof.RandomGeometry.CutBoundaryProduct
import Papers.WP.Proof.Local.WeilPetersson.ReferencePants

/-! An actual complete-surface cut with the full number of original
distinct simple cuffs is trivalent by its exact Euler profile. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge GlobalFactory WP.Geometry.HyperbolicCusps
open WP.V5.Local.Statements

/-- The native stable cut pieces all have genus zero and exactly three
labelled ends when the cut has the full original pants dimension. -/
theorem actual_full_rank_native_cut_trivalent
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    {r g n : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Function.Injective κ)
    (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
      (Ico 0 (Classes.length Δ (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
    (hGenus : CompleteFiniteType.geometricGenus Δ hf = g)
    (hStable : WP.Stable g n) (hRank : r = pantsDimension g n) :
    let D := cutData Δ κ hi hs hd hf β
    ∀ c : Fin D.components, D.genus c = 0 ∧ D.boundaryCount c = 3 := by
  let D := cutData Δ κ hi hs hd hf β
  change ∀ c : Fin D.components, D.genus c = 0 ∧ D.boundaryCount c = 3
  have hEuler := cut_euler Δ κ hi hs hd hf β
  change (∑ c : Fin D.components, D.genus c) + r + 1 =
    CompleteFiniteType.geometricGenus Δ hf + D.components at hEuler
  rw [hGenus] at hEuler
  have hMin (c : Fin D.components) : 3 ≤ 2 * D.genus c + D.boundaryCount c :=
    cut_stable Δ κ hi hs hd hf β c
  have hBound : 3 * D.components ≤ 2 * (∑ c, D.genus c) + n + 2 * r := by
    have h := Finset.sum_le_sum
      (s := (Finset.univ : Finset (Fin D.components))) (fun c _ => hMin c)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, D.sum_boundaryCount] at h
    change D.components * 3 ≤ 2 * (∑ c, D.genus c) + (n + 2 * r) at h
    omega
  change 2 < 2 * g + n at hStable
  unfold pantsDimension at hRank
  have hG : (∑ c, D.genus c) = 0 := by omega
  have hG₀ (c : Fin D.components) : D.genus c = 0 := by
    have hh := Finset.single_le_sum (f := D.genus) (fun d _ => Nat.zero_le (D.genus d))
      (Finset.mem_univ c)
    omega
  have hFaces : 3 * D.components = n + 2 * r := by omega
  have hSide : (∑ _c : Fin D.components, 3) = ∑ c : Fin D.components, D.boundaryCount c := by
    rw [D.sum_boundaryCount, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    change D.components * 3 = n + 2 * r
    omega
  have hSideMin (c : Fin D.components) : 3 ≤ D.boundaryCount c := by
    simpa only [hG₀ c, mul_zero, zero_add] using hMin c
  intro c
  have hB := (Finset.sum_eq_sum_iff_of_le (fun d _ => hSideMin d)).mp hSide c (Finset.mem_univ c)
  exact ⟨hG₀ c, hB.symm⟩

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
