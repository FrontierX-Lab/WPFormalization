import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinDensity

/-! Sparse rectangles recover the comparison near the corner of each face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory

def BoxTests : Prop :=
  ∀ (g n : ℕ), 3 ≤ g → 0 < n → ∀ q : List (Fin n × ℝ), 0 < q.length →
    2 * n + q.length ≤ 3 * g - 3 → (q.map Prod.fst).Nodup → radii q →
    (∀ z ∈ q, z.2 < ShortExit.bound) → (∀ z ∈ q, z.2 < 1 / 2) →
    boxIntegral (labelMass g n) q 0 = boxIntegral (boundaryValue g n) q 0

theorem box_small (h : BoxTests) (hg : 3 ≤ g) (hn : 0 < n)
    (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j) (hp : 0 < (active L).card)
    (hs : 2 * n + (active L).card ≤ 3 * g - 3)
    (hb : ∀ i, L i < ShortExit.bound) (hc : ∀ i, L i < 1 / 2) :
    (V) g n L = boundaryValue g n L := by
  have hf : Continuous ((V) g n) := by unfold boundaryVolumeModel; fun_prop
  have hu : Continuous (boundaryValue g n) := by unfold boundaryValue; fun_prop
  refine box_recover hf hu (active L).toList 0 L ?_ ?_ ?_
  · intro i hi
    simp only [active,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] at hi
    exact le_antisymm (hL i) hi
  · intro q he hq h₁ h₂
    have hl : q.length = (active L).card := by simpa using congrArg List.length he
    rw [← box_actual hg hn q hq 0 (fun _ => le_rfl)]
    exact h g n hg hn q (by omega) (by omega) (by rw [he]; exact Finset.nodup_toList _)
      hq h₁ h₂
  intro i hi
  simp only [active,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and] at hi
  exact ⟨hi,hb i,hc i⟩

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
