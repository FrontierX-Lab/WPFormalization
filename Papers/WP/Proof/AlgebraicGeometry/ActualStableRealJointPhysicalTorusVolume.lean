import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalTorusMoment

/-! The actual one-holed torus volume at every positive boundary length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut

namespace Trinion.Single

theorem volume (L : Fin 1 → ℝ) (hL : ∀ i, 0 < L i) :
    (actualWPModuliMeasure 1 1 L univ).toReal = (L 0 ^ 2 + 4 * Real.pi ^ 2) / 48 := by
  let T : Fixed := ⟨1,1,by decide,L,fun i => (hL i).le⟩
  have h := evaluate (S := T) hL (show 0 < (1 : ℕ) by decide) (0 : Fin 1)
    (sampleRepresentation T) rfl rfl
  exact h.trans (by change Real.pi ^ 2 / 12 + L 0 ^ 2 / 48 = _; ring)

theorem scalar (x : ℝ) (hx : 0 < x) :
    (actualWPModuliMeasure 1 1 (fun _ => x) univ).toReal =
      (x ^ 2 + 4 * Real.pi ^ 2) / 48 :=
  volume _ (fun _ => hx)


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
