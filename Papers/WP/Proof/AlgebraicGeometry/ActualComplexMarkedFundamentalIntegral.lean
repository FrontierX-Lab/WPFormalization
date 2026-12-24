import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedStabilizerWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexTracePartitionStokes

/-! The fundamental pairing for compact orbit spaces, computed by any finite cutoff cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

open MeasureTheory

namespace FiniteCover

variable (R : P.Pairs) {N M : ℕ} (U : FiniteCover P N)

def cutoffs : Cutoffs P (Fin N) where
  piece := U.piece
  covers := U.covers
  finite _ _ _ := ⟨Finset.univ, Eventually.of_forall fun _ a _ => Finset.mem_univ a⟩

def pair : (realDiagram R).evenClass d →ₗ[ℝ] ℝ :=
  (U.tracePartition R).integral (U.exchange R U)

theorem pair_eq (V : FiniteCover P M) : V.pair R = U.pair R :=
  (U.tracePartition R).integral_eq (U.exchange R U) (V.exchange R V) (U.exchange R V)

theorem pair_mk (β : (realDiagram R).closedForms (2 * d)) :
    U.pair R (((realDiagram R).exactForms (2 * d)).mkQ β) =
      ∑ k, ∫ z, (U.normalized R k).realWeight z *
        β.val.val (U.normalized R k).target z (Pi.basisFun ℝ (Fin (2 * d))) := rfl

end FiniteCover

variable (R : P.Pairs) [CompactSpace P.Orbits]

def compactCover : FiniteCover P (P.finite_cover R).choose :=
  (P.finite_cover R).choose_spec.some

end Pieces

variable {Y : ι → Family g n}
    [∀ i, SmoothOfRelativeDimension (dimension g n) (Y i).ground]
    (hY : StableMarkedFamilyOver.chartAtlas Y) (hr : 2 < 2 * g + n)
    [CompactSpace (pieces Y (dimension g n)).Orbits]

/-- The canonical pairing on actual top cohomology. -/
def fundamentalIntegral : (presentation hY hr).C.evenClass (dimension g n) →ₗ[ℝ] ℝ :=
  let R := (pieces Y (dimension g n)).pairs hY hr
  (Pieces.compactCover R).pair R

open MeasureTheory

theorem fundamentalIntegral_mk {N : ℕ} (U : (pieces Y (dimension g n)).FiniteCover N)
    (β : (presentation hY hr).C.closedForms (2 * dimension g n)) :
    fundamentalIntegral hY hr (((presentation hY hr).C.exactForms
      (2 * dimension g n)).mkQ β) =
      ∑ k, ∫ z, (U.normalized ((pieces Y (dimension g n)).pairs hY hr) k).realWeight z *
        β.val.val (U.piece k).target z (Pi.basisFun ℝ (Fin (2 * dimension g n))) := by
  let R := (pieces Y (dimension g n)).pairs hY hr
  let V := Pieces.compactCover R
  change V.pair R _ = _
  rw [U.pair_eq R V]
  exact U.pair_mk R β

/-- Integrate the top component of a class in the full even de Rham ring. -/
def evenIntegral : (presentation hY hr).C.evenCohomologyRing →ₗ[ℝ] ℝ :=
  (presentation hY hr).C.integrateEven (dimension g n) (fundamentalIntegral hY hr)

/-- The compact case needs no countability restriction on algebraic chart indices. -/
def compactConnections : (presentation hY hr).Connections := by
  let R := (pieces Y (dimension g n)).pairs hY hr
  let _ (i : ι) : LocallyOfFiniteType (Y i).ground := by
    have : Smooth (Y i).ground := SmoothOfRelativeDimension.smooth (dimension g n) _
    infer_instance
  exact fun k => (Pieces.compactCover R).cutoffs.connection R k

def compactPsi : Fin n → (presentation hY hr).C.evenClass 1 :=
  (presentation hY hr).psi (compactConnections hY hr)

theorem compactPsi_eq (T : ∀ k, (presentation hY hr).X.Frames k)
    (D : ∀ k, OpenComplexLineConnection (presentation hY hr).C
      ((presentation hY hr).X.line k (T k))) :
    compactPsi hY hr = (presentation hY hr).X.realPsi T D :=
  (presentation hY hr).psi_independent (compactConnections hY hr) T D


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
