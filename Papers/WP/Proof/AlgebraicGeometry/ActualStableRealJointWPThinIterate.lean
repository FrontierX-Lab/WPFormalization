import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinUnfold

/-! Iterated cusp-pair orbits on the parent and successive cut surfaces. -/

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
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN
open scoped ENNReal

namespace Sweep

def rest (L : Fin n → ℝ) (i : Fin n) (k : ℕ) :=
  (List.ofFn L).eraseIdx i.val ++ List.replicate k 0

theorem rest_nonneg {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i) (i : Fin n) (k : ℕ) :
    Nonneg (rest L i k) := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · have ht := List.mem_of_mem_eraseIdx h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    exact hL j
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact le_rfl

theorem rest_length (L : Fin n → ℝ) (i : Fin n) (k : ℕ) :
    (rest L i k).length + 2 = n + (k+1) := by
  have h := i.isLt
  simp only [rest,List.length_append,List.length_replicate,List.length_eraseIdx,List.length_ofFn]
  rw [ite_eq_left h]
  omega

def tree (hg : 3 ≤ g) :
    List (Fin n × ℝ) → (L : Fin n → ℝ) → (∀ i, 0 ≤ L i) → ℝ
  | [], L, _ => labelMass g n L
  | (i,r)::q, L, hL =>
    let T := rest L i q.length
    (orbital hg T (rest_nonneg hL i q.length) (relativeMass g T r
      (fun x => if hx : 0 ≤ x then tree hg q _ (update_nonneg hL i hx) else 0))).toReal

theorem tree_nonneg (hg : 3 ≤ g) (q : List (Fin n × ℝ)) (L : Fin n → ℝ)
    (hL : ∀ i, 0 ≤ L i) : 0 ≤ tree hg q L hL := by
  cases q with
  | nil => exact ENNReal.toReal_nonneg
  | cons a q =>
    obtain ⟨i,r⟩ := a
    exact ENNReal.toReal_nonneg

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
