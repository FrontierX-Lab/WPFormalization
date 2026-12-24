import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleChambers
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndAssembly
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPManyReflectedClass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPTrinion

/-! The actual reflected identification and logarithmic class on every stable marked sphere. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Physical.Holonomy.Goldman.Periods.Reflection

variable {n : ℕ} (h : 2 < 2 * 0 + n)
local notation "D" => actualWPPants 0 n h
local notation "P" => actualWPPeripheral 0 n h

theorem sphere_all_cuts (i : Fin (WP.dimension 0 n)) :
    ∃ A : Cut (D) i, (∀ v ∈ ends A, ForwardEnd (P) v) ∧ (ends A).length = n := by
  obtain ⟨hs,l,r,hc,⟨U⟩,⟨V⟩⟩ := single_chambers (D) i
  exact chamber_cut (D) i (actualWPPeripheral_positive 0 n h) hs hc U V

theorem sphere_actual_class : HasCuffClass h (cohomologyData 0 n) := by
  by_cases hn : n = 3
  · subst n
    exact Physical.trinion_wp
  have hd : 0 < WP.dimension 0 n := by unfold WP.dimension; omega
  obtain ⟨L,e,ho,hL,hg,he⟩ := cuff_reversal (D)
  choose R hf hc using sphere_all_cuts h
  rw [cohomologyData_stable h]
  exact stableData_cuff_class h (Drop.Several.reflected_sphere_class h hd L e ho hL hg he R hf hc)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
