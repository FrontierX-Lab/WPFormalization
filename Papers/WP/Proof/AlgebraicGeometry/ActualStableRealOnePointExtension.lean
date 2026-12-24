import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealWeightedReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointAlgClosedValuativeModel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableShortCubicDiagonalAffinePoints
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassZChartRescaleReadout

/-! Extend a short cubic with its original marking over the valuation ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * g + n)

open WeierstrassProjective

theorem elliptic_valuative : Valuative 1 1 := by
  intro V L _ _ _ _ _ _ _ _ D
  let _ : Algebra ℚ V := ((algebraMap ℂ V).comp (algebraMap ℚ ℂ)).toAlgebra
  let _ : Algebra ℚ L := ((algebraMap V L).comp (algebraMap ℚ V)).toAlgebra
  obtain ⟨A,B,E,he,hm,h⟩ := exists_actualStableOnePointAlgClosed_puncturedMarkedShortModel D
  obtain ⟨u,a,b,hab,ha,hb⟩ := normalize_short V A B h
  have hn (I : Ideal V) (hI : I.IsPrime) : ¬ (a ∈ I ∧ b ∈ I) := by
    rintro ⟨ha',hb'⟩
    apply hI.ne_top
    rcases hab with rfl|rfl
    · exact I.eq_top_of_isUnit_mem ha' isUnit_one
    · exact I.eq_top_of_isUnit_mem hb' isUnit_one
  let e : MarkedFamilyIso D.prestable.projection (toBase L A B)
      D.prestable.marks (fun _ => mark L A B) :=
    ⟨E, he, fun i => by rw [Subsingleton.elim i 0]; exact hm⟩
  exact ⟨cubicStableMarkedCurveFamily V a b hn,
    ⟨(e.trans (projectiveRescaleMarkedCubicIso u ha hb)).trans
      (actualStableShortCubicCartesianIso (U := L) a b hn)⟩⟩

theorem elliptic_compact {d : ℕ} (P : Pieces (families (g := 1) (n := 1) (by decide)) d) :
    CompactSpace P.Orbits :=
  compact_of_valuative _ P elliptic_valuative


end WP.AlgebraicGeometry.MarkedCurves.StableReal
