import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAtlasUnionMixed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointActual

/-! Pure cotangent numbers on any geometric atlas of the stable moduli stack. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)
  {ι : Type} {Y : ι → Family g n} [∀ i, LocallyOfFiniteType (Y i).ground]
  {P : Pieces Y (WP.dimension g n)} (R : P.Pairs) (hY : StableMarkedFamilyOver.chartAtlas Y)


include hY in
theorem actualMixed_cotangent {N : ℕ} (U : P.FiniteCover N)
    (a : AtlasUnion.Connections R) (e : Fin n → ℕ) :
    actualMixed hr 0 e = AtlasUnion.cotangent R U a e := by
  let _ := finiteType hr
  let _ := actual_compact hr
  rw [actual_pure]
  exact AtlasUnion.cotangent_eq (comparisons hr) R (atlas hr) hY hr
    (Pieces.compactCover (comparisons hr)) U (connections hr) a e

include hY in
theorem compactMixed_cotangent (h : CompactSpace (domains hr).Orbits) {N : ℕ}
    (U : P.FiniteCover N) (a : AtlasUnion.Connections R) (e : Fin n → ℕ) :
    compactMixed hr h 0 e = AtlasUnion.cotangent R U a e :=
  actualMixed_cotangent hr R hY U a e

include hY in
theorem actualMixed_compactCover [CompactSpace P.Orbits]
    (a : AtlasUnion.Connections R) (e : Fin n → ℕ) :
    actualMixed hr 0 e = AtlasUnion.cotangent R (Pieces.compactCover R) a e :=
  actualMixed_cotangent hr R hY (Pieces.compactCover R) a e

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
