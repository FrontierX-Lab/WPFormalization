import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinOrbit

/-! Normalize by the mass of the physical child before the next FN integration. -/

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

def child (g : ℕ) (T : List ℝ) (x : ℝ) := (V) g (T.length + 1) (x :: T).get

theorem child_cont (g : ℕ) (T : List ℝ) : Continuous (child g T) := by
  have hc : Continuous (fun x : ℝ => (fun i : Fin (T.length+1) => (x :: T).get i)) := by
    apply continuous_pi
    intro i
    cases i using Fin.cases
    · exact continuous_id
    next i => exact (show Continuous (fun _ : ℝ => T.get i) from continuous_const)
  exact (show Continuous ((V) g (T.length+1)) by unfold boundaryVolumeModel; fun_prop).comp hc

variable (hg : 3 ≤ g) (T : List ℝ) (hT : Nonneg T)

include hg hT in
theorem child_mass {x : ℝ} (hx : 0 ≤ x) :
    0 < child g T x ∧ volumeAt (g, x :: T) = ENNReal.ofReal (child g T x) := by
  have hs : Stable g (T.length+1) := by unfold Stable; omega
  have hp (i : Fin (T.length+1)) : 0 ≤ (x :: T).get i :=
    (show Nonneg (x :: T) from List.forall_mem_cons.mpr ⟨hx,hT⟩) _ (List.get_mem (x :: T) i)
  have hw := Numerical.volume topologicalPsiTheory (Nat.succ_pos _) hs _ hp
  change _ = child g T x at hw
  rw [← hw]
  constructor
  · exact actualWP_mass_pos ⟨g,_,hs,_,hp⟩
  rw [ENNReal.ofReal_toReal (actualWPModuliMeasure_finite _ _ _ hs hp)]
  exact ite_eq_left hs

def relativeMass (g : ℕ) (T : List ℝ) (r : ℝ) (f : ℝ → ℝ) :=
  (Ioo 0 r).indicator (fun x => ENNReal.ofReal (f x / child g T x))

theorem relativeMass_meas (g : ℕ) (T : List ℝ) (r : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (relativeMass g T r f) :=
  (hf.div (child_cont g T).measurable).ennreal_ofReal.indicator measurableSet_Ioo

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
