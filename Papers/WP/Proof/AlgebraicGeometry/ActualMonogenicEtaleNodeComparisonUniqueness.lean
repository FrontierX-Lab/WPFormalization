import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicEtaleNodeComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveMonicReducedResolution

/-! The fundamental differential uniquely determines the actual
finite-dual comparison on a common monic and original étale node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry

variable {K : Type} [Field K] {r : K[X]}

private abbrev A (r : K[X]) := Localization.Away r
private abbrev P (r : K[X]) := Polynomial (A r)
private abbrev B {r : K[X]} (p : P r) := AdjoinRoot p
private abbrev N (K : Type) [Field K] := NodeTensor.CoordinateRing K (0 : K)
private abbrev E (K : Type) [Field K] := actualUniversalNodeNativeAdjunction K (0 : K)

local instance monogenicNodeUniquenessRing (K : Type) [Field K] : CommRing (N K) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing K (0 : K)))

variable {p : P r} (hr : r ≠ 0) (hp : p.Monic)
  (C : Type) [CommRing C] [Algebra K C] [Algebra (B p) C] [IsScalarTower K (B p) C]
  [Algebra.Etale (B p) C]
  [Algebra (N K) C] [IsScalarTower K (N K) C] [Algebra.Etale (N K) C]

include hr hp in
omit [IsScalarTower K (B p) C] [Algebra.Etale (B p) C] in
/-- Two maps of the actual adjunction lines on the common étale chart
agree when they carry the same original fundamental differential. -/
theorem actualMonogenicEtaleNodeComparison_unique :
    letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    ∀ (e f : C ⊗[N K] E K →ₗ[C] C ⊗[B p] Module.Dual (A r) (B p)),
      e.comp (actualEtaleNodeFundamentalDifferential K (0 : K) C) =
        f.comp (actualEtaleNodeFundamentalDifferential K (0 : K) C) → e = f :=
  actualEtaleNodeAdjunctionComparison_unique K (0 : K) C (actualMonogenicEtaleDualFrame hr hp C)

variable [CharZero K] [IsReduced (B p)]

/-- The actual finite-dual comparison selected by its original
fundamental differential. -/
def actualMonogenicEtaleNodeComparison :
    letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    C ⊗[N K] E K ≃ₗ[C] C ⊗[B p] Module.Dual (A r) (B p) :=
  Classical.choose (exists_actualMonogenicEtaleNodeComparison hr hp C)

/-- The comparison preserves the original fundamental differential as
an exact equality of actual module maps. -/
theorem actualMonogenicEtaleNodeComparison_fundamental :
    letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    (actualMonogenicEtaleNodeComparison hr hp C).toLinearMap.comp
      (actualEtaleNodeFundamentalDifferential K (0 : K) C) =
        actualMonogenicEtaleFundamentalDifferential hr hp C :=
  Classical.choose_spec (exists_actualMonogenicEtaleNodeComparison hr hp C)

end WP.AlgebraicGeometry
