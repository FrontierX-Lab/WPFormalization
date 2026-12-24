import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.TwoDartBoundaryFloor
import Papers.WP.Proof.Geometry.HyperbolicFreeConjugacy
import Papers.WP.Proof.Topology.PeriodicPath.PeriodicPathContinuity

/-! A two-arm floor loop retains its free class when the chosen initial
edge is moved to the other vertex or the traversal is reversed. -/

noncomputable section
set_option autoImplicit false

open Set Function unitInterval
open scoped unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.Topology.PeriodicPathLift

/-- The two prescribed paths make the actual closed loop in their written
order, keeping the same two half-intervals as the geometric floor. -/
def twoArmClosedLoop {X : Type*} [TopologicalSpace X] {x y : X}
    (P : Path x y) (Q : Path y x) : ClosedLoop X where
  map := (P.trans Q).toContinuousMap
  closed := (P.trans Q).source.trans (P.trans Q).target.symm

/-- Cyclically moving the initial vertex is literal free homotopy,
via the periodic extension of the original parametrized loop. -/
theorem two_arm_closed_loop_freelyHomotopic_rotate
    {X : Type*} [TopologicalSpace X] {x y : X} (P : Path x y) (Q : Path y x) :
    (twoArmClosedLoop P Q).FreelyHomotopic (twoArmClosedLoop Q P) := by
  let f := twoArmClosedLoop P Q
  let T := Homeomorph.refl X
  have hEnd : f.map 1 = T (f.map 0) := f.closed.symm
  let A := periodicExtension T f.map hEnd
  have hPer : Periodic A 1 := periodicExtension_add_one T f.map hEnd
  have hAt (t : I) : A t.val = f.map t := periodicExtension_on_unit T f.map hEnd t
  refine freelyHomotopic_of_parameter_shift A A.continuous 1 (1/2) hPer f
    (twoArmClosedLoop Q P) ?_ ?_
  · intro t
    simpa only [mul_one] using (hAt t).symm
  · intro t
    rw [mul_one]
    by_cases ht : t.val ≤ 1/2
    · let s : I := ⟨t.val+1/2,⟨by linarith [t.property.1],by linarith⟩⟩
      change (Q.trans P) t = A s.val
      rw [hAt s]
      change (Q.trans P) t = (P.trans Q) s
      rcases eq_or_lt_of_le t.property.1 with hz | hz
      · have hT : t = 0 := Subtype.ext hz.symm
        have hS : s.val ≤ 1/2 := by dsimp [s]; linarith
        rw [hT,(Q.trans P).source,Path.trans_apply,dite_eq_left hS]
        have hK : (⟨2*s.val,mul_pos_mem_iff zero_lt_two |>.2 ⟨s.property.1,hS⟩⟩ : I) = 1 := by
          apply Subtype.ext
          dsimp [s]
          linarith
        rw [hK,P.target]
      · have hS : ¬ s.val ≤ 1/2 := by dsimp [s]; linarith
        rw [Path.trans_apply,dite_eq_left ht,Path.trans_apply,dite_eq_right hS]
        congr 1
        apply Subtype.ext
        dsimp [s]
        ring
    · have ht' := lt_of_not_ge ht
      let s : I := ⟨t.val-1/2,⟨by linarith,by linarith [t.property.2]⟩⟩
      have hShift : t.val+1/2 = s.val+1 := by dsimp [s]; ring
      rw [hShift,hPer,hAt s]
      change (Q.trans P) t = (P.trans Q) s
      have hS : s.val ≤ 1/2 := by dsimp [s]; linarith [t.property.2]
      rw [Path.trans_apply,dite_eq_right ht,Path.trans_apply,dite_eq_left hS]
      congr 1
      apply Subtype.ext
      dsimp [s]
      ring

/-- Reversing both paths and interchanging their order is literally the
reverse of the same actual two-arm loop. -/
theorem two_arm_closed_loop_reverse
    {X : Type*} [TopologicalSpace X] {x y : X} (P : Path x y) (Q : Path y x) :
    (twoArmClosedLoop P Q).reverse = twoArmClosedLoop Q.symm P.symm := by
  apply ClosedLoop.ext_map
  ext t
  change (P.trans Q).symm t = (Q.symm.trans P.symm) t
  rw [Path.trans_symm]

end WP.V5.Stage1.GeodesicNeighborhood
