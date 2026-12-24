import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAtlasUnionInclusions
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFullInclusionChern

/-! Common cotangent classes for any two systems of real chart connections. -/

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

abbrev Connections :=
  ∀ i : Fin n, OpenComplexLineConnection (realDiagram R)
    ((realMarked R).line i (realFrames R i))

def classes (a : Connections R) : Fin n → (realDiagram R).evenClass 1 :=
  fun i => (a i).firstChernQuotient

def common {N : ℕ} (U : P.FiniteCover N) : Connections (pairs R S h k hr) :=
  let V := (left_full R S h k hr).push U
  fun i => V.cutoffs.connection (pairs R S h k hr) i

theorem left_psi (a : Connections R) (c : Connections (pairs R S h k hr)) (i : Fin n) :
    (first R S h k hr).pullbackQuotient 2 (classes (pairs R S h k hr) c i) =
      classes R a i :=
  (left_full R S h k hr).pullback_chern (a i) (c i)
    fun w x _ => left_frame R S h k hr i w x

theorem right_psi (b : Connections S) (c : Connections (pairs R S h k hr)) (i : Fin n) :
    (second R S h k hr).pullbackQuotient 2 (classes (pairs R S h k hr) c i) =
      classes S b i :=
  (right_full R S h k hr).pullback_chern (b i) (c i)
    fun w x _ => right_frame R S h k hr i w x

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.AtlasUnion
