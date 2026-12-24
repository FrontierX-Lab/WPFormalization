import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPantsAtom

/-! Insert the removed pants into the child coordinates and reindex the labelled components. -/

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


variable {m : ℕ} {Z : Fin m → Fixed} {D : MulticurveCutData n r}

structure Parts (D : MulticurveCutData n r) (Z : Fin m → Fixed) where
  index : Fin (m+1) ≃ Fin D.components
  root : Fin (m+1)
  pants : D.genus (index root) = 0
  cuffs : D.boundaryCount (index root) = 3
  genus : ∀ i, (Z i).g = D.genus (index (root.succAbove i))
  ends : ∀ i, (Z i).n = D.boundaryCount (index (root.succAbove i))

namespace Parts

variable (B : Parts D Z)
local notation "X" => (fun j => PositiveFNDomain (D.genus j) (D.boundaryCount j))
local notation "ν" => (fun j => positiveCoordinateMeasure (D.genus j) (D.boundaryCount j))
local notation "T" => (fun j => (X) (B.index j))
local notation "V" => (fun j => (ν) (B.index j))

def children (y : labels Z) : ∀ i : Fin m, (T) (B.root.succAbove i) :=
  fun i => coordinateCast (B.genus i) (B.ends i) ((Z i).F.chart (y i))

def base := coordinateCast B.pants.symm B.cuffs.symm (origin 0 3)

def assemble (y : labels Z) : CutFNPositiveChildren D :=
  MeasurableEquiv.piCongrLeft X B.index
    ((MeasurableEquiv.piFinSuccAbove T B.root).symm (B.base,B.children y))

theorem base_dirac : (V) B.root = Measure.dirac B.base := by
  have h := (coordinate_heq B.pants.symm B.cuffs.symm).map_eq
  rw [pants_atom,Measure.map_dirac' (coordinateCast _ _).measurable] at h
  exact h.symm

theorem children_preserving :
    MeasurePreserving B.children (Measure.pi fun i => (Z i).μ)
      (Measure.pi fun i => (V) (B.root.succAbove i)) :=
  by
    let _ (i : Fin m) : SigmaFinite ((V) (B.root.succAbove i)) := coordinate_sigma _ _
    exact measurePreserving_pi _ _ fun i => coordinate_marked (Z i) (B.genus i) (B.ends i)

theorem assemble_preserving :
    MeasurePreserving B.assemble (Measure.pi fun i => (Z i).μ) (Measure.pi ν) := by
  let _ (c : Fin D.components) : SigmaFinite ((ν) c) := coordinate_sigma _ _
  let _ (c : Fin (m+1)) : SigmaFinite ((V) c) := coordinate_sigma _ _
  have hs := (measurePreserving_piFinSuccAbove V B.root).symm
  have hr := measurePreserving_piCongrLeft ν B.index
  have hbase : MeasurePreserving (Prod.mk B.base) (Measure.pi fun i => (V) (B.root.succAbove i))
      (((V) B.root).prod (Measure.pi fun i => (V) (B.root.succAbove i))) :=
    ⟨measurable_prodMk_left,by rw [B.base_dirac,Measure.dirac_prod]⟩
  exact hr.comp (hs.comp (hbase.comp B.children_preserving))

def parameters (u : twists Z r) : Raw D := (u.1,B.assemble u.2)

theorem parameters_preserving : MeasurePreserving B.parameters (input Z r) (rawMeasure D) := by
  let _ (c : Fin D.components) : SigmaFinite ((ν) c) := coordinate_sigma _ _
  exact (MeasurePreserving.id volume).prod B.assemble_preserving

end Parts

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
