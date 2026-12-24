import Papers.WP.Proof.AlgebraicGeometry.ActualCommonNodalMarkedCotangent
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalCanonicalCotangentLine

/-! The actual universal cotangent on its original relative nodal charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
    {g : ℕ} (F : StableMarkedCurveFamily S g 0)

private abbrev C := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev W := pullback (p F) (p F)
private abbrev σ := pullback.diagonal (p F)
private abbrev q := pullback.snd (p F) (p F)
private abbrev c := stableUnpointedUniversalDiagonalProj_toProduct F
private abbrev mark := stableUnpointedUniversalCanonicalMark F

local instance universalNodalCotangentProper : IsProper (p F) := F.prestable.proper
local instance universalNodalCotangentOriginalNoetherian : IsLocallyNoetherian (C F) :=
  LocallyOfFiniteType.isLocallyNoetherian (p F)
local instance universalNodalCotangentProductNoetherian : IsLocallyNoetherian (W F) :=
  LocallyOfFiniteType.isLocallyNoetherian (q F)
local instance universalNodalCotangentOriginalSeparated : (C F).IsSeparated := by
  constructor
  have h : IsSeparated (p F ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h
local instance universalNodalCotangentProductSeparated : (W F).IsSeparated := by
  constructor
  have h : IsSeparated (q F ≫ terminal.from (C F)) := inferInstance
  rwa [terminal.comp_from] at h

variable {B : Type} [CommRing B] (u w : B)

local instance universalNodalCotangentNodeRing : CommRing (OriginalRing u w) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))

/-- The genuine universal cotangent line on the original parameter curve, read
on its common étale chart, is the native adjunction line at the original marking. -/
def actualUniversalNodalCotangentAdjunctionIso
    (v : Spec (CommRingCat.of B) ⟶ C F)
    (D : ActualCommonNodalMarkedProjComparison (c F) (q F) (mark F) u w v) :
    letI := expandedMark_originalAdjunctionCoefficientAlgebra u w
    letI := actualUniversalNodeNativeAdjunctionModule B (u * w)
    (Scheme.Modules.pullback v).obj (stableUnpointedUniversalCanonicalCotangent F) ≅
      tilde (ModuleCat.of B
        (B ⊗[OriginalRing u w] actualUniversalNodeNativeAdjunction B (u * w))) := by
  let G := stableUnpointedUniversalStableMarkedFamily F
  exact actualCommonNodalMarkedCotangentAdjunctionIso u w G 0 (c F) (q F) rfl v D

/-- The actual universal contraction is covered by unchanged open charts and
by common étale charts carrying the native nodal adjunction readout. -/
theorem actualUniversalNodalCotangent_chartAt (y : C F) :
    (∃ U : (W F).affineOpens, σ F y ∈ U.val ∧ IsIso (pullback.snd (c F) U.property.fromSpec)) ∨
    ∃ (B : Type) (_ : CommRing B) (u w : B) (v : Spec (CommRingCat.of B) ⟶ C F),
      y ∈ Set.range v ∧
      ∃ _D : ActualCommonNodalMarkedProjComparison (c F) (q F) (mark F) u w v,
        letI := expandedMark_originalAdjunctionCoefficientAlgebra u w
        letI := actualUniversalNodeNativeAdjunctionModule B (u * w)
        Nonempty ((Scheme.Modules.pullback v).obj (stableUnpointedUniversalCanonicalCotangent F) ≅
          tilde (ModuleCat.of B
            (B ⊗[OriginalRing u w] actualUniversalNodeNativeAdjunction B (u * w)))) := by
  let G := cartesianStableFamily F (p F)
  let : Flat (q F) := G.prestable.flat
  rcases actualMarkedContraction_chartAt (q F) (σ F) (pullback.diagonal_snd (p F)) (mark F)
    (stableUnpointedUniversalCanonicalMark_contracts F)
    (fun K _ v => (G.prestable.geometricFibres K v).nodal)
    (stableUnpointedUniversalDiagonal_lineNeighbourhood_exists F)
    (stableUnpointedUniversalCanonicalMark_restrict F) y with h | ⟨B, _, u, w, v, hy, ⟨D⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨B, _, u, w, v, hy, D, ⟨actualUniversalNodalCotangentAdjunctionIso F u w v D⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
