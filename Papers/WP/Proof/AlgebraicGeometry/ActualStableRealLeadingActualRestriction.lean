import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingIntegralKernel

/-! Reduce the entire fibre action to exact restriction and its zero-twist child coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements

open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}


namespace Adapted

variable {V : LengthView μ r} {w : S.Words} {pr : ℝ × ℝ → E}
local notation "H" => MulAction.stabilizer S.G w
variable (A : Adapted S V w pr)

namespace Rim

variable {A} (C : A.Rim)
variable {m : ℕ} {Z : Fin m → Fixed} (x : PositiveLengths r) (B : Parts A.D Z)

structure Restriction where
  restrict : H →* groups Z
  onto : Surjective restrict
  exactness : restrict.ker = Subgroup.closure C.generators
  child : ∀ (u : H) y,
    (A.read (u • A.sewn x B (0,y))).2.2 = B.assemble (restrict u • y)

variable {C x B}

def Restriction.sewing (K : C.Restriction x B) : A.Sewing x B where
  restrict := K.restrict
  onto := K.onto
  child := K.child
  twist := A.all_turns x B C.covariant
  kernel u hu := by
    have h : u ∈ Subgroup.closure C.generators := by
      rw [← K.exactness]
      exact hu
    obtain ⟨n,hn⟩ := C.generated h
    refine ⟨n,fun y => ?_⟩
    dsimp only
    rw [hn,A.read_sewn]
    simp [shift,Parts.parameters]
  dehn j := by
    obtain ⟨u,hu,hh⟩ := C.basic j
    refine ⟨u,?_,fun y => ?_⟩
    · change u ∈ K.restrict.ker
      rw [K.exactness]
      exact Subgroup.subset_closure hu
    dsimp only
    rw [hh,A.read_sewn]
    simp [shift,Parts.parameters]

end Rim
end Adapted

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
