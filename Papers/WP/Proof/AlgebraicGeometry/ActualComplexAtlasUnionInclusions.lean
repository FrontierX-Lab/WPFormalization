import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAtlasUnionPairs

/-! Both component atlases give full inclusions, preserving the actual frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.AtlasUnion

variable {g n d : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g n}
  {P : Pieces Y d} {Q : Pieces Z d}


variable (R : P.Pairs) (S : Q.Pairs) (h : StableMarkedFamilyOver.chartAtlas Y)
    (k : StableMarkedFamilyOver.chartAtlas Z) (hr : 2 < 2 * g + n)

open Pieces

theorem left_full : FullInclusion R (pairs R S h k hr) (first R S h k hr) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ _ _ _ => ⟨Equiv.refl _⟩,?_⟩
  intro j y _
  exact P.covers h ((charts P Q).curve j y)

theorem right_full : FullInclusion S (pairs R S h k hr) (second R S h k hr) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ _ _ _ => ⟨Equiv.refl _⟩,?_⟩
  intro j y _
  exact Q.covers k ((charts P Q).curve j y)

variable [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]

set_option maxHeartbeats 1400000 in
-- Compare the two descriptions of the same conormal frame on a source arrow.
theorem left_frame (m : Fin n) (a : Arrow R) (x : RealModel d) :
    ((realMarked (pairs R S h k hr)).line m (realFrames (pairs R S h k hr) m)).changeFrame
      ((first R S h k hr).onArrow a) x =
      ((realMarked R).line m (realFrames R m)).changeFrame a x := rfl

set_option maxHeartbeats 1400000 in
-- The second inclusion also preserves the chosen universal spans and all frames.
theorem right_frame (m : Fin n) (a : Arrow S) (x : RealModel d) :
    ((realMarked (pairs R S h k hr)).line m (realFrames (pairs R S h k hr) m)).changeFrame
      ((second R S h k hr).onArrow a) x =
      ((realMarked S).line m (realFrames S m)).changeFrame a x := rfl

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.AtlasUnion
