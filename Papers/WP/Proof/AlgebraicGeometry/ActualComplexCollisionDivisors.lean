import Papers.WP.Proof.AlgebraicGeometry.ActualComplexCollisionVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAtlasUnionMixed

/-! Geometric data of the collisions of a new marked section with the retained markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

open WP.External.TopPairing Pieces


variable {g n M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    {R : P.Pairs} {S : Q.Pairs}
    (F : OpenSmoothChartMap (realDiagram S) (realDiagram R))


abbrev exception (i : Fin n) :=
  ratio (markedLine S i.succ) (F.pullbackLineFrames (markedLine R i))

structure Divisors where
  sectionAt : ∀ i, OpenLineSection (exception F i)
  disjoint : ∀ i j, i ≠ j → ∀ l x, x ∈ (realDiagram S).chart l →
    (sectionAt i).coord l x ≠ 0 ∨ (sectionAt j).coord l x ≠ 0
  old : ∀ i, SectionAlongZeros (sectionAt i) (markedLine S i.succ)
  extra : ∀ i, SectionAlongZeros (sectionAt i) (markedLine S 0)

variable {F} (D : Divisors F) (U : FiniteCover P N) (V : FiniteCover Q M)
    (a : AtlasUnion.Connections R) (b : AtlasUnion.Connections S)

def exceptionConnection (F : OpenSmoothChartMap (realDiagram S) (realDiagram R))
    (i : Fin n) : OpenComplexLineConnection (realDiagram S) (exception F i) :=
  ratioConnection (b i.succ) (F.pullbackLineConnection (a i))

def exceptionWeight (F : OpenSmoothChartMap (realDiagram S) (realDiagram R))
    (i : Fin n) : Weight (exception F i) :=
  (markedWeight S V i.succ).ratioWeight ((markedWeight R U i).pull F)

local notation "E" => exceptionConnection a b F

theorem retained (F : OpenSmoothChartMap (realDiagram S) (realDiagram R))
    (i : Fin n) :
    (b i.succ).inEvenRing = F.evenRingPullback (a i).inEvenRing +
      (exceptionConnection a b F i).inEvenRing :=
  F.chern_of_pullback_tensor (a i) (exceptionConnection a b F i) (b i.succ) (ratioIso _ _)

include D U V

theorem Divisors.self (i : Fin n) : (E i).inEvenRing * (b i.succ).inEvenRing = 0 :=
  vanish S V (exceptionWeight U V F i) (D.sectionAt i) (D.old i) (E i) (b i.succ)

theorem Divisors.cross (i j : Fin n) (hij : i ≠ j) :
    (E i).inEvenRing * (E j).inEvenRing = 0 :=
  vanish S V (exceptionWeight U V F i) (D.sectionAt i)
    (along _ (D.sectionAt j) (D.disjoint i j hij)) (E i) (E j)

theorem Divisors.fresh (i : Fin n) : (b 0).inEvenRing * (E i).inEvenRing = 0 := by
  have h := separate S V (exceptionWeight U V F i) (D.sectionAt i) (D.extra i) (E i) (b 0)
  obtain ⟨A,B,he⟩ := h.symm
  exact (b 0).mul_zero_of_separate_representatives (E i) A B he

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
