import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinJointOuter

/-! The conditional orbit weight is measurable in the physical neck radius. -/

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

abbrev rootIndex (i : Fin n) (m : ℕ) : Fin (n+m) := ⟨0, by have := i.isLt; omega⟩

theorem rest_zero (i : Fin n) (k : ℕ) :
    rest 0 i k = List.replicate (n+k-1) 0 := by
  apply List.eq_replicate_iff.mpr
  constructor
  · have := rest_length 0 i k
    omega
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_eraseIdx h)
    rfl
  exact (List.mem_replicate.mp h).2

variable (hg : 3 ≤ g) (i : Fin n) (q : List (Fin n × ℝ))

def nextMass (x : ℝ) := if hx : 0 ≤ x then tree hg q (Function.update 0 i x)
  (update_nonneg (fun _ => le_rfl) i hx) else 0

theorem next_meas (hq : radii q) : Measurable (nextMass hg i q) := by
  let f (x : ℝ) := boxIntegral ((V) g n) q (Function.update 0 i x)
  have hf : Continuous f := (box_cont (by unfold boundaryVolumeModel; fun_prop) q).comp
    ((cont_update i).comp (continuous_const.prodMk continuous_id))
  have he : nextMass hg i q = (Ici 0).indicator f := by
    funext x
    by_cases hx : 0 ≤ x
    · have hx' : x ∈ Ici 0 := hx
      rw [nextMass,dite_eq_left hx,indicator_of_mem hx']
      exact tree_volume hg (Nat.zero_lt_of_lt i.isLt) q hq _ _
    have hx' : x ∉ Ici 0 := hx
    rw [nextMass,dite_eq_right hx,indicator_of_notMem hx']
  exact he.symm ▸ hf.measurable.indicator measurableSet_Ici

def weight (x : ℝ) := ENNReal.ofReal (nextMass hg i q x / child g (rest 0 i q.length) x)

theorem weight_meas (hq : radii q) : Measurable (weight hg i q) :=
  ((next_meas hg i q hq).div (child_cont _ _).measurable).ennreal_ofReal

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
