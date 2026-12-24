import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSimpleEquation

/-! The geometric equation alone determines the disk property.
The evaluation maps of the cut can have been rescaled independently. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

open ArbitraryLogarithmic WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.GroundSections TopologicalSpace

namespace Evaluation

variable {g n k l u v d e : ℕ} {F : StableMarkedCurveFamily ground g n}
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve
local notation "O" => Split.opens F
local notation "U" => Split.units F
local notation "E" => actualAffineSectionRing_gradeInclusion q O U
local notation "p₀" => IsLocalRing.closedPoint ℂ
local notation "frame" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "dom" => Split.W O
variable {D : Cut F d u}

attribute [local instance] Split.Divisor.finite Split.Divisor.reduced
  Split.Divisor.closed Split.Divisor.lft

variable (B : Split.Divisor F d) (y : B.Z)
    {j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}
local notation "pt" => Split.point q B.f y
local notation "res" => openCoefficientRestriction

def Geometric (D : Cut F d u) := ∃ B : Split.Divisor F d, D.eqn = B.toCut.eqn

variable {i : Fin u} (A : Place D i)

theorem Place.lies (hd : 0 < d) (he : D.eqn = B.toCut.eqn) :
    ∃ y : B.Z, A.point = Split.point q B.f y := by
  let _ : IsProper q := F.prestable.proper
  have hm : A.point p₀ ∈ Set.range B.f := by
    by_contra ho
    have hs := Split.outside O U B.sectionValue (Split.unit F) (Split.frame_affine F)
      B.f (frame).covers B.equation ho
    have hn := A.detects d hd B.sectionValue hs
    exact hn ((congrArg (D.eval i) he).symm.trans (D.vanishes i))
  obtain ⟨b,hb⟩ := hm
  exact ⟨b,ext_of_apply_closedPoint_eq q A.section_eq (Split.point_ground q B.f b)
    (hb.symm.trans (Split.point_value q B.f b p₀).symm)⟩

theorem Place.has_disk (hd : 0 < d) (he : Geometric D) :
    ∃ T : Forget.Fibre.Disk q, T.point 0 = A.point := by
  obtain ⟨B,hB⟩ := he
  obtain ⟨z,hz⟩ := A.lies B hd hB
  rw [hz]
  exact disk B z

variable (T : Forget.Fibre.Disk F.prestable.projection)

theorem Place.simple (hd : 0 < d) (he : Geometric D)
    (hp : T.point 0 = A.point) (hj : ⊤ ≤ A.point ⁻¹ᵁ dom j) :
    coeff T j D 0 = 0 ∧ deriv (coeff T j D) 0 ≠ 0 := by
  obtain ⟨B,hB⟩ := he
  obtain ⟨z,hz⟩ := A.lies B hd hB
  apply simple_coeff B z T (hp.trans hz) _ hB
  rw [← Split.point_value q B.f z p₀,← hz]
  exact hj (Opens.mem_top p₀)

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
