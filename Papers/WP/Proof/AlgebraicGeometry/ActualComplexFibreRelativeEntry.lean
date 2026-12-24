import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeSymbol
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEnergyProjection

/-! The curvature entry in oriented real coordinates is the sum of the
actual square integrals in any local presentation of the symbol. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

open WP.Geometry.Cohomology WP.External.TopPairing

variable {g n d a b : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {k : DetFrames P} {C : Charts k a b}
    (R : P.Pairs) (T : Potentials C) (i : Index Y) (x : RealModel d)

abbrev AtPoint := Symbol (T.value ((changeMap R).onIndex i)) ((changeMap R).onChart i x)

def along (j : Fin (2 * d)) :=
  fderiv ℝ ((changeMap R).onChart i) x (Pi.basisFun ℝ (Fin (2 * d)) j)

theorem entry_eq (hx : x ∈ (realDiagram R).chart i) (S : AtPoint R T i x)
    (j l : Fin (2 * d)) :
    entry R T i x j l = S.integral (along R i x j) (along R i x l) := by
  have hp := (changeMap R).mapsChart i hx
  have hs := (T.smooth _).contDiffAt (((diagram R).chartOpen _).mem_nhds hp)
  rw [entry, Set.indicator_of_mem hx]
  exact S.projection (along R i x j) (along R i x l) hs

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
