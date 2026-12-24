import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNeckExtension

/-! Prescribe all lengths of a realized simple cut directly in the actual marked FN chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

namespace Leading.Fixed.Trinion

open WP.V5.Local.BorderedSource WP.V5.Stage1.DisjointCarriers
open WP.External.HyperbolicPacking

theorem choose_lengths {r : ℕ} {w : S.Words} (K : NeckCut S r w)
    (x : Fin r → ℝ) (hx : ∀ i, 0 < x i) :
    ∃ σ : S.Reps, ∀ j : Fin r, physicalLength
      (σ.val.hom (if 1 < r ∧ j.val = 0 then K.b else K.b * K.a)) = x j := by
  let W := K.extend
  let F := (exists_chart W.pants).some
  let t : PositiveLengths r := ⟨x,hx⟩
  let u := (fnRead W.pants F W.D W.slot
    (F.chart.symm ⟨(fun _ => 1,fun _ => 0),fun _ => zero_lt_one⟩)).2
  obtain ⟨σ,hσ⟩ := Quot.exists_rep (W.join F t u)
  change BorderedWP.toMarkedClass σ = _ at hσ
  refine ⟨σ,fun j => ?_⟩
  have he := read_axis F W.slot σ j (W.neck j)
  rw [hσ,W.join_read] at he
  exact he.symm

theorem same_length {w : S.Words} (K : NeckCut S 2 w) (x : ℝ) (hx : 0 < x) :
    ∃ σ : S.Reps, physicalLength (σ.val.hom K.b) = x ∧
      physicalLength (σ.val.hom (K.b * K.a)) = x := by
  obtain ⟨σ,hσ⟩ := choose_lengths K (fun _ => x) (fun _ => hx)
  have h := hσ 0
  have k := hσ 1
  rw [ite_eq_left (by decide)] at h
  rw [ite_eq_right (by decide)] at k
  exact ⟨σ,h,k⟩

end Leading.Fixed.Trinion


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
