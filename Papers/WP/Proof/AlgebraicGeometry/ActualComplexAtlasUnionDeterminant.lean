import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAtlasUnionChern
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneHermitian

/-! A shared determinant difference on two arbitrary full presentations. -/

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




def triple (A : DetFrames P) (B : DetFrames Q) : DetFrames (charts P Q) := by
  rintro ⟨i | j, s⟩
  · exact A ⟨i, s⟩
  · exact B ⟨j, s⟩

variable (A : DetFrames P) (B : DetFrames Q)

abbrev LogConnection (R : P.Pairs) (A : DetFrames P) :=
  OpenComplexLineConnection (realDiagram R) (detReal R A)

def commonLog {N : ℕ} (U : P.FiniteCover N) :
    LogConnection (pairs R S h k hr) (triple A B) :=
  let V := (left_full R S h k hr).push U
  V.cutoffs.detConnection (pairs R S h k hr) (triple A B)

set_option maxHeartbeats 1400000 in
-- Unfold the three determinant frames through the disjoint union and real coordinates.
theorem left_factor (a : Arrow R) (x : RealModel d) :
    (detReal (pairs R S h k hr) (triple A B)).changeFrame ((first R S h k hr).onArrow a) x =
      (detReal R A).changeFrame a x := rfl

set_option maxHeartbeats 1400000 in
-- Unfold the three determinant frames through the disjoint union and real coordinates.
theorem right_factor (a : Arrow S) (x : RealModel d) :
    (detReal (pairs R S h k hr) (triple A B)).changeFrame ((second R S h k hr).onArrow a) x =
      (detReal S B).changeFrame a x := rfl

theorem left_log (a : LogConnection R A)
    (c : LogConnection (pairs R S h k hr) (triple A B)) :
    (first R S h k hr).pullbackQuotient 2 c.firstChernQuotient = a.firstChernQuotient :=
  (left_full R S h k hr).pullback_chern a c
    fun w x _ => left_factor R S h k hr A B w x

theorem right_log (b : LogConnection S B)
    (c : LogConnection (pairs R S h k hr) (triple A B)) :
    (second R S h k hr).pullbackQuotient 2 c.firstChernQuotient = b.firstChernQuotient :=
  (right_full R S h k hr).pullback_chern b c
    fun w x _ => right_factor R S h k hr A B w x

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.AtlasUnion
