import Papers.WP.Proof.AlgebraicGeometry.ActualRealRelabelInclusion
import Papers.WP.Proof.AlgebraicGeometry.ActualRealRelabelFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFullInclusionChern

/-! The two restrictions of the same geometric cotangent classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Relabel

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}



variable (σ : Equiv.Perm (Fin n)) {P : Pieces Y d} (R : P.Pairs)
    (h : StableMarkedFamilyOver.chartAtlas Y) (hr : 2 < 2 * g + n)
variable [∀ i, LocallyOfFiniteType (Y i).ground]

open Pieces

abbrev Connections :=
  ∀ k : Fin n, OpenComplexLineConnection (realDiagram R)
    ((realMarked R).line k (realFrames R k))

def classes (a : Connections R) : Fin n → (realDiagram R).evenClass 1 :=
  fun k => (a k).firstChernQuotient

def common {N : ℕ} (U : P.FiniteCover N) : Connections (pairs σ R h hr) :=
  let V := (full σ R h hr false).push U
  fun k => V.cutoffs.connection (pairs σ R h hr) k

set_option maxHeartbeats 1200000 in
-- The two Chern quotients use the same comparison functions restricted to a side.
theorem pullback (b : Bool) (a : Connections R) (c : Connections (pairs σ R h hr))
    (k : Fin n) :
    (inclusion σ R h hr b).pullbackQuotient 2 (classes (pairs σ R h hr) c k) =
      classes R a (labels σ b k) :=
  (full σ R h hr b).pullback_chern (a (labels σ b k)) (c k)
    fun i x _ => frame σ R h hr b k i x

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Relabel
