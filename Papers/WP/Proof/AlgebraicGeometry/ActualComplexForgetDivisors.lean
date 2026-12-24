import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetLineChern
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexCollisionDivisors
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkedLine

/-! The retained cotangent relation and collision products under a map of germs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Descent

open WP.External.TopPairing Pieces
open Collision (ratio markedLine markedWeight Weight ratioConnection ratioIso vanish separate along)


variable {g n M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    {R : P.Pairs} {S : Q.Pairs}

structure MarkedMap (S : Q.Pairs) (R : P.Pairs) where
  map : LocalMap (realDiagram S) (realDiagram R)
  matchAt : ∀ i, map.Matches (markedLine R i)

variable (F : MarkedMap S R)


abbrev exception (i : Fin n) :=
  Collision.ratio (markedLine S i.succ) ((F.matchAt i).line)

structure Divisors where
  sectionAt : ∀ i, OpenLineSection (exception F i)
  disjoint : ∀ i j, i ≠ j → ∀ l x, x ∈ (realDiagram S).chart l →
    (sectionAt i).coord l x ≠ 0 ∨ (sectionAt j).coord l x ≠ 0
  old : ∀ i, SectionAlongZeros (sectionAt i) (markedLine S i.succ)
  extra : ∀ i, SectionAlongZeros (sectionAt i) (markedLine S 0)

variable {F} (D : Divisors F) (U : FiniteCover P N) (V : FiniteCover Q M)
    (a : AtlasUnion.Connections R) (b : AtlasUnion.Connections S)

def exceptionConnection (F : MarkedMap S R)
    (i : Fin n) : OpenComplexLineConnection (realDiagram S) (exception F i) :=
  ratioConnection (b i.succ) ((F.matchAt i).connection (a i))

def exceptionWeight (F : MarkedMap S R)
    (i : Fin n) : Weight (exception F i) :=
  (markedWeight S V i.succ).ratioWeight ((F.matchAt i).weight (markedWeight R U i))

local notation "E" => exceptionConnection a b F

set_option synthInstance.maxHeartbeats 155000 in
-- Compare the two additive inclusions on even cohomology.
set_option maxHeartbeats 1650000 in
-- Both representatives live on the original unrefined charts.
theorem retained (F : MarkedMap S R)
    (i : Fin n) :
    (b i.succ).inEvenRing = F.map.pull (a i).inEvenRing +
      (exceptionConnection a b F i).inEvenRing :=
  by
    let c := (F.matchAt i).connection (a i)
    let e := exceptionConnection a b F i
    have ht := (ratioIso _ _).firstChernQuotient_eq (b i.succ) (c.tensor e)
    rw [OpenComplexLineConnection.firstChernQuotient_tensor] at ht
    rw [← (F.matchAt i).chern]
    unfold OpenComplexLineConnection.inEvenRing
    rw [ht,map_add]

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

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Descent
