import Papers.WP.Proof.AlgebraicGeometry.ActualComplexIntegralOperator

/-! An actual trace partition for the analytic stable marked curve diagram. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

open MeasureTheory
variable (R : P.Pairs) {N M : ℕ}

theorem operator_transfer (u v : Cutoff P) (Ω : IntegralOperator (realDiagram R)) :
    Integrable (fun z => u.realWeight z * Ω.val u.target (realMass R u.target v) z) ∧
    Integrable (fun w => realMass R v.target u w * Ω.val v.target v.realWeight w) ∧
    (∫ z, u.realWeight z * Ω.val u.target (realMass R u.target v) z) =
      ∫ w, realMass R v.target u w * Ω.val v.target v.realWeight w := by
  classical
  let C := realDiagram R
  obtain ⟨hi,ht⟩ := Ω.compact v.target _ v.smoothReal v.hasCompactSupport
    (fun _ h => v.inside (v.tsupportReal h))
  apply support_transfer R u v hi (ht.trans v.tsupportReal)
  intro z hz
  have H := good_near R u.target v (z := z) (u.inside hz)
  filter_upwards [eventually_eventually_nhds.mpr H, (C.chartOpen _).mem_nhds
    (show z ∈ C.chart u.target from u.inside hz)] with w hw hw'
  let J := Branches R u.target v (complexify d z)
  let _ := fibre_finite R (u.inside hz) v.compact v.inside
  let _ := Fintype.ofFinite J
  rw [finsum_eq_sum_of_fintype]
  let A := branchArrow R u.target v (u.inside hz)
  have ho (a : J) : w ∈ C.overlap (A a) := by
    have e := hw.self_of_nhds.1 a
    rw [sheetMove,Arrow.homeo_source] at e
    exact e
  let χ := fun a : J => v.realWeight ∘ C.arrow (A a)
  have he : realMass R u.target v =ᶠ[𝓝 w] fun r => ∑ a : J, χ a r := by
    filter_upwards [hw] with r h
    rw [h.2.2.2, finsum_eq_sum_of_fintype]
    rfl
  have hv := v.smoothReal.differentiable (by simp)
  refine (Ω.sum _ w hw' χ _ ?_ he).trans ?_
  · intro a
    exact (hv _).comp w (((C.smooth _).contDiffAt
      ((C.overlapOpen _).mem_nhds (ho a))).differentiableAt (by simp))
  · exact Finset.sum_congr rfl fun a _ => Ω.shift (A a) w (ho a) v.realWeight (hv _)

namespace FiniteCover

def tracePartition (U : FiniteCover P N) : TracePartition (realDiagram R) N where
  chart k := (U.normalized R k).target
  weight k := (U.normalized R k).realWeight
  smooth k := (U.normalized R k).smoothReal
  compact k := (U.normalized R k).hasCompactSupport
  inside k _ h := (U.normalized R k).inside ((U.normalized R k).tsupportReal h)
  mass k i := realMass R i (U.normalized R k)
  smoothMass k i := (mass_smooth R (U.normalized R k) i).comp (complexify d).contDiff.contDiffOn
    (fun _ h => h)
  one _ _ h := U.partition R h

theorem exchange (U : FiniteCover P N) (V : FiniteCover P M) :
    (U.tracePartition R).Exchange (V.tracePartition R) :=
  fun Ω k l => operator_transfer R (U.normalized R k) (V.normalized R l) Ω

end FiniteCover

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
