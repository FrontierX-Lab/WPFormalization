import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinBoxCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalPositive

/-! Place each pair of cusps in the actual FN quotient with arbitrary other ends. -/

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
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements
open scoped ENNReal

namespace Sweep

abbrev Nonneg (T : List ℝ) := ∀ x ∈ T, 0 ≤ x

variable (hg : 3 ≤ g) (T : List ℝ) (hT : Nonneg T)

abbrev source : Fixed :=
  ⟨g, T.length + 2, by unfold Stable; omega, (0 :: 0 :: T).get, fun i =>
    (show Nonneg (0 :: 0 :: T) by
      simp only [Nonneg,List.forall_mem_cons]
      exact ⟨le_rfl,le_rfl,hT⟩) _ (List.get_mem (0 :: 0 :: T) i)⟩

local notation "S₀" => source hg T hT

def labels : BoundaryList (S₀) 0 (0 :: T) where
  get := (indexAfter (0 :: T)).trans (allAfter (T.length+1))
  length_eq j := by
    rw [getElem!_pos (0 :: T) j.val (Finset.mem_range.mp j.property)]
    rfl

def slot (T : List ℝ) : Other (0 :: T) := ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩

theorem exists_code :
    ∃ w : (S₀).Words, Ends (S₀) 0 ((labels hg T hT).get (slot T)).val w :=
  choose_ends (S := S₀) (by
    change 0 < pantsDimension g (T.length + 2)
    unfold pantsDimension; omega)
    0 _ ((labels hg T hT).get (slot T)).property

def code := (exists_code hg T hT).choose

def orbital (q : ℝ → ℝ≥0∞) :=
  ∫⁻ x, wordSeries (code hg T hT) (fun z => q z.2) ((S₀).section_exists.choose x) ∂(S₀).ν

theorem unfold_orbital (q : ℝ → ℝ≥0∞) (hq : Measurable q) :
    orbital hg T hT q = ∫⁻ x, q x * (volumeAt (g, x :: T) * ENNReal.ofReal x) ∂Leading.ray := by
  have H := ((exists_code hg T hT).choose_spec.integral (labels hg T hT) (slot T) q hq).2
  simpa only [orbital,code,exterior,Description.content,slot,List.eraseIdx_cons_zero,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,mul_one] using H

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
