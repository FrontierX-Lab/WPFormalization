import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAtlasUnionDeterminant
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAtlasUnionMixed

/-! Evaluate a polynomial in the actual determinant and marked Chern classes.
Restriction to a full collection of charts preserves the evaluation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.AtlasUnion

variable {g n d : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g n}
  {P : Pieces Y d} {Q : Pieces Z d}


variable (R : P.Pairs) (S : Q.Pairs) (h : StableMarkedFamilyOver.chartAtlas Y)
    (k : StableMarkedFamilyOver.chartAtlas Z) (hr : 2 < 2 * g + n)

open Pieces

variable [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]


abbrev Test (n : ℕ) := ∀ A : Type, [CommRing A] → A → (Fin n → A) → A

def Natural (p : Test n) : Prop :=
  ∀ {A B : Type} [CommRing A] [CommRing B] (f : B →+* A) (k : B) (x : Fin n → B),
    f (p B k x) = p A (f k) (fun i => f (x i))

def evaluate (p : Test n) (u : (realDiagram R).evenClass 1)
    (x : Fin n → (realDiagram R).evenClass 1) : (realDiagram R).evenCohomologyRing :=
  @p _ (realDiagram R).evenCohomologyCommRing
    (DirectSum.of (realDiagram R).evenClass 1 u)
    (fun i => DirectSum.of (realDiagram R).evenClass 1 (x i))

variable {N M : ℕ} (U : FiniteCover P N) (V : FiniteCover Q M)

def value (p : Test n) (u : (realDiagram R).evenClass 1)
    (x : Fin n → (realDiagram R).evenClass 1) : ℝ :=
  (realDiagram R).integrateEven d (U.pair R) (evaluate R p u x)

omit [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground] in
theorem value_eq (F : OpenSmoothChartMap (realDiagram R) (realDiagram S))
    (hf : FullInclusion R S F) (p : Test n) (hp : Natural p)
    (u : (realDiagram R).evenClass 1) (v : (realDiagram S).evenClass 1)
    (x : Fin n → (realDiagram R).evenClass 1) (y : Fin n → (realDiagram S).evenClass 1)
    (hl : F.pullbackQuotient 2 v = u) (hx : ∀ i, F.pullbackQuotient 2 (y i) = x i) :
    value R U p u x = value S V p v y := by
  unfold value
  refine Eq.trans ?_ (hf.integrate U V _)
  refine congrArg ((realDiagram R).integrateEven d (U.pair R)) ?_
  unfold evaluate
  rw [@hp _ _ (realDiagram R).evenCohomologyCommRing
    (realDiagram S).evenCohomologyCommRing F.pullbackEven]
  simp_rw [F.pullbackEven_of,hl,hx]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.AtlasUnion
