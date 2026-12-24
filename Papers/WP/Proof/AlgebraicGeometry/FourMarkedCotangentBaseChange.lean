import Papers.WP.Proof.AlgebraicGeometry.GlobalFourMarkedStableFamily
import Papers.WP.Proof.Geometry.ActualGlobalConormalBaseChangeIso

/-! The actual cotangent line sheaves of the four-marked family and their Cartesian pullbacks. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.Geometry WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The conormal of the original section in the actual stable family. -/
def markedCotangent {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
    (j : Fin n) : S.Modules := SectionConormal.conormal (F.prestable.marks j)

theorem globalFourMarked_cotangent_locallyFree (K : Type) [Field K] (j : Fin 4) :
    (markedCotangent (globalFourMarkedStableFamily K) j).IsLocallyFree :=
  GlobalConormal.psiCandidate_locallyFree K j

/-- Pull back the same intrinsic conormal along any base map. -/
def fourMarkedCotangent_baseChange (K : Type) [Field K] {T : Scheme.{0}}
    (g : T ⟶ projectiveLine K) (j : Fin 4) :
    (Scheme.Modules.pullback g).obj (markedCotangent (globalFourMarkedStableFamily K) j) ≅
      markedCotangent (changedFourMarkedStableFamily K g) j :=
  GlobalConormal.BaseChange.changedPsiIso K g j

end WP.AlgebraicGeometry.MarkedCurves
