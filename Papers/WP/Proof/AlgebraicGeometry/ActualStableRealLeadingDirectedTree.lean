import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedPhysicalPeriodKernel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingOrientedGroup

/-! View the chosen neck axes as the actual oriented cut tree. -/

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

open WP.V5.Local.CutTree WP.V5.Local.BorderedSource

namespace Rim

variable {A} (C : A.Rim)

def axis (i : Fin r) := C.pants.axis (A.index i)

theorem simple : IsSimpleCut S.Source.val C.axis := by
  refine ⟨fun i => C.pants.simple _,fun i j hij => C.pants.disjoint _ _ ?_⟩
  exact fun h => hij (Sum.inl.inj (A.slot.symm.injective h))

abbrev Chamber := Vertex S.Source.val C.axis

def wall (i : Fin r) := orderedLiftedWall S.Source.val C.axis i 1

structure Directed where
  left : Fin r → C.Chamber
  right : Fin r → C.Chamber
  edges : ∀ i, left i ≠ right i ∧
    (C.wall i).val ⊆ frontier (CutTree.componentRegion S.Source.val C.axis (left i)) ∧
    (C.wall i).val ⊆ frontier (CutTree.componentRegion S.Source.val C.axis (right i)) ∧
    original_singleton_cut_collapse S.Source.val C.axis i (left i) =
      actualSingleCutComponentEquiv S.Source.val (C.axis i) (C.pants.sides (A.index i)).left ∧
    original_singleton_cut_collapse S.Source.val C.axis i (right i) =
      actualSingleCutComponentEquiv S.Source.val (C.axis i) (C.pants.sides (A.index i)).right

theorem directed : Nonempty C.Directed := by
  obtain ⟨l,v,h⟩ := exists_original_physical_kernel_directed_edges S.Source.val C.axis C.simple
    (fun i => C.pants.sides (A.index i))
  exact ⟨⟨l,v,h⟩⟩

def Chamberwise (f : S.M.geometricAut) : Prop := ∀ v : C.Chamber, ∃ b : Deck S.Source.val,
  ∀ d : Deck S.Source.val, d • v = v → f.val d = b * d * b⁻¹

def Noncyclic : Prop :=
  ∀ v : C.Chamber, ¬IsCyclic (CutTree.componentStabilizer S.Source.val C.axis v)

end Rim
end Adapted

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
