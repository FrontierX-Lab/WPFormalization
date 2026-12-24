import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinKappa

/-! It suffices to compare a small subset of boundary profiles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials

def PhysicalTests : Prop :=
  ∀ (g n : ℕ), 3 ≤ g → 0 < n →
    ∀ L : Fin n → ℝ, (∀ i, 0 ≤ L i) →
      0 < (Finset.univ.filter fun i => 0 < L i).card →
      2 * n + (Finset.univ.filter fun i => 0 < L i).card ≤ 3 * g - 3 →
      (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L

theorem support {g : ℕ} {d : List ℕ} (hg : 3 ≤ g)
    (hl : d.length = 1 ∨ size d ≤ dimension g d.length)
    (hd : d.length = 1 ∨ ∀ i ∈ d, i = 0 ∨ 4 ≤ i)
    (hz : ∃ i ∈ d, i ≠ 0)
    (T : Fin d.length → ℝ) (ht : ∀ i, 0 < T i) :
    let I := Finset.univ.filter fun i => 0 < face d.get T i
    0 < I.card ∧ 2 * d.length + I.card ≤ 3 * g - 3 := by
  intro I
  constructor
  · obtain ⟨i,hi,h⟩ := hz
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      simpa only [face,ite_eq_right h] using ht j⟩⟩
  have hi : I.card ≤ d.length := by simpa using Finset.card_le_univ I
  rcases hd with hd|hd
  · omega
  rcases hl with hl|hl
  · omega
  have hf : 3 * d.length + I.card ≤ size d := by
    calc
      _ = ∑ i, (3 + if 0 < face d.get T i then 1 else 0 : ℕ) := by
        simp [Finset.sum_add_distrib,Finset.sum_boole,I,Nat.mul_comm]
      _ ≤ ∑ i, max (d.get i) 3 := Finset.sum_le_sum (by
        intro i _
        split
        next hp =>
          rcases hd _ (List.get_mem d i) with h|h
          · rw [face,ite_eq_left h] at hp
            exact (lt_irrefl _ hp).elim
          omega
        omega)
      _ = size d := by
        rw [← List.sum_ofFn]
        change (List.ofFn ((fun i => max i 3) ∘ d.get)).sum = _
        rw [← List.map_ofFn,List.ofFn_get]
        rfl
  unfold dimension at hl
  omega

theorem tests_of_physical (H : PhysicalTests) : Tests := by
  intro g hg d hn hl hd hz hs
  refine sample_face topologicalPsiTheory d hn (by unfold Stable; omega) hs ?_
  intro T ht
  have hp := support hg hl hd hz T ht
  apply H g d.length hg hn _ _ hp.1 hp.2
  intro i
  unfold face
  split
  · exact le_rfl
  exact (ht _).le

theorem physical_iff : Descendant.PrimitiveBoundary ↔ PhysicalTests := by
  constructor
  · intro h g n hg hn L hL _ _
    exact measured_iff.mpr (primitive_iff.mp h) g n L (by unfold Stable; omega) hL
  exact fun h => primitive_iff.mpr (tests_of_physical h)

theorem higher_physical_iff : HigherBoundary ↔ PhysicalTests :=
  actual_boundary_from_three.symm.trans physical_iff

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
