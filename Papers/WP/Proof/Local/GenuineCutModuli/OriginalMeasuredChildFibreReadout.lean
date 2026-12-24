import Papers.WP.Proof.Local.GenuineCutModuli.MarkedCutJointCoordinates
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberJointRepresentationReadout

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

open scoped MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking WP.V5.Local.Representation
open WP.V5.BoundaryRelabelProposal

universe u v w
variable {Ψ : PsiTheory} {WG : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} WG} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)
  {n r : ℕ} (D : MulticurveCutData n r) (stable : ∀ c, Stable (D.genus c) (D.boundaryCount c))
  {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
  (Z : BorderedWP.ZeroSliceIdentification P) (Aut : GeometricMarkingGroup P)
  (B : BorderedWP.InversePrecompositionAction P (fun _ => 0) Aut)
  (U : MarkedClass P → MarkedParameters W D stable) (c : Fin D.components)

local notation "S" => W.typeData (D.genus c) (D.boundaryCount c) (stable c)
local notation "Q" => (S).referencePeripheral
local notation "F" => (Slices.typeSource _ _ (stable c)).family
local notation "face" x:max => cutLengthFace D x c
local notation "χ" x:max => (F).coordinates (face x).val (face x).nonnegative
local notation "L" x:max => D.boundaryLengths (x).val c
local notation "pt" ρ:max => Z.marked (BorderedWP.toMarkedClass ρ)
local notation "params" x:max z:max => markedCutOfJointCoordinates W Slices D stable x z

/-- On an actual fixed length fibre, the two marked child classes read
from the chart have the same inverse precomposition relation as their
original restricted holonomy representatives. -/
theorem original_measured_child_fibre_readout
    (J : Deck (S).reference.val →* Deck R.val)
    (hRep : ∀ ρ : BorderedWP.MarkedRepresentation P (fun _ => 0),
      ∃ v : PieceRepresentation W D stable (U (pt ρ)).1.val c,
        v.val = restrictMarkedHolonomy J ρ.val ∧
          BorderedWP.toMarkedClass v = (U (pt ρ)).2 c)
    (x : PositiveLengths r) (f : Aut.geometricAut)
    (k : MappingClass Q (S).markingGroup) (ρ : BorderedWP.MarkedRepresentation P (fun _ => 0))
    (y z : ∀ d : Fin D.components, PositiveFNDomain (D.genus d) (D.boundaryCount d))
    (hy : U (pt ρ) = params x y)
    (hz : U (Z.marked (BorderedWP.move P _ B (mappingClassOf P Aut f) (BorderedWP.toMarkedClass ρ))) =
      params x z)
    (hAct : ∀ u v : PieceRepresentation W D stable x.val c,
      u.val = restrictMarkedHolonomy J ρ.val →
      v.val = restrictMarkedHolonomy J (BorderedWP.precompose P _ f ρ) →
      BorderedWP.toMarkedClass v =
        BorderedWP.move Q _ ((F).action (L x) (face x).nonnegative) k (BorderedWP.toMarkedClass u)) :
    (χ x).chart.symm (z c) =
      BorderedWP.move Q _ ((F).action (L x) (face x).nonnegative) k ((χ x).chart.symm (y c)) := by
  let τ : BorderedWP.MarkedRepresentation P (fun _ => 0) := ⟨_,B.admissible f ρ⟩
  have hτ : BorderedWP.move P _ B (mappingClassOf P Aut f) (BorderedWP.toMarkedClass ρ) =
      BorderedWP.toMarkedClass τ := B.on_representatives f ρ
  rw [hτ] at hz
  have hRead (σ : BorderedWP.MarkedRepresentation P (fun _ => 0))
      (u : ∀ d : Fin D.components, PositiveFNDomain (D.genus d) (D.boundaryCount d))
      (p : MarkedParameters W D stable) (hp : p = params x u)
      (h : ∃ v : PieceRepresentation W D stable p.1.val c,
        v.val = restrictMarkedHolonomy J σ.val ∧ BorderedWP.toMarkedClass v = p.2 c) :
      ∃ v : PieceRepresentation W D stable x.val c,
        v.val = restrictMarkedHolonomy J σ.val ∧
          BorderedWP.toMarkedClass v = (χ x).chart.symm (u c) := by
    subst p
    exact h
  obtain ⟨u,hu,huMark⟩ := hRead ρ y _ hy (hRep ρ)
  obtain ⟨v,hv,hvMark⟩ := hRead τ z _ hz (hRep τ)
  rw [←hvMark,←huMark]
  exact hAct u v hu hv

end WP.V5.GenuineChildCut
