import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySidePointFibre
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestNonrightAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideActualFibreCount

/-! The inverse-degree bias of the actual finite forest law cancels
the exact number of original patch slots at every nonright code. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal

open Common VertexRoot CyclicReroot FiniteUniformRootMark FiniteAnySidePriorProposal
open FiniteForestCoding MeasureTheory Set
open WP.V5.Brownian.BC.Geometry
open scoped ENNReal

private theorem anySideKeyImage_subset_strict {N : ℕ} {v : AnySideChartKey}
    (u : AnySideKeyFibre N v) :
    anySideKeyImage u ⊆ {x | StrictAdmissible 0 v.1 x} := by
  obtain ⟨u,h⟩ := u
  subst v
  unfold anySideKeyImage
  split_ifs
  · exact anySideChartImage_subset_strict u
  · exact empty_subset _

private theorem anySideKeyImage_empty_of_size {N : ℕ} {v : AnySideChartKey}
    (h : v.1.numLeaves ≠ N) (u : AnySideKeyFibre N v) : anySideKeyImage u = ∅ := by
  have hS : anySideChartTargetShape u.val = v.1 := congrArg Sigma.fst u.property
  have hCount := anySideChartLeafCount_eq_target u.val
  rw [hS] at hCount
  have hNe : anySideChartLeafCount u.val ≠ N+1 := by
    intro he
    exact h (Nat.add_right_cancel (hCount.symm.trans he))
  unfold anySideKeyImage
  rw [ite_eq_right hNe]

private theorem anySide_point_mass_one (q : MarkedCode)
    (h : StrictAdmissible 0 q.1 q.2.1) (hn : noRightCubicAngles (forgetMark q)) :
    ∑' u : AnySideKeyFibre q.1.numLeaves ⟨q.1,q.2.2.1⟩,
      (anySideKeyImage u).indicator (fun _ => anySideChartWeight u.val) q.2.1 = 1 := by
  let K := AnySideKeyFibre q.1.numLeaves ⟨q.1,q.2.2.1⟩
  let S : Set K := {u | q.2.1 ∈ anySideKeyImage u}
  let w (u : K) := anySideChartWeight u.val
  have hIndicator (u : K) :
      (anySideKeyImage u).indicator (fun _ => anySideChartWeight u.val) q.2.1 = S.indicator w u := by
    rfl
  simp_rw [hIndicator]
  rw [← tsum_subtype S w]
  change ∑' u : AnySidePointFibre q, anySideChartWeight u.val.val = 1
  simp_rw [anySidePointFibre_weight]
  let e := anySidePointFibreEquiv q
  exact (e.tsum_eq (fun a => (actualForestChartDegree q a : ℝ≥0∞)⁻¹)).trans
    (actualForestChartFibre_inverseDegree_sum q h hn)

private theorem anySide_original_chart_density (N : ℕ) (v : AnySideChartKey) :
    (fun x : Coordinates v.1 => ∑' u : AnySideKeyFibre N v,
      (anySideKeyImage u).indicator (fun _ => anySideChartWeight u.val) x)
      =ᵐ[WP.V5.BC.angleVolume v.1]
        (if v.1.numLeaves = N then {x | StrictAdmissible 0 v.1 x} else ∅).indicator 1 := by
  obtain ⟨s,i⟩ := v
  by_cases hS : s.numLeaves = N
  · subst N
    filter_upwards [angleVolume_ae_noRightCubicAngles s] with x hX
    rw [ite_eq_left rfl]
    by_cases hx : StrictAdmissible 0 s x
    · let q : MarkedCode := ⟨s,x,i,⟨0,indexDegree_pos i⟩,triangleSide 0 0⟩
      have hx' : x ∈ {y : Coordinates s | StrictAdmissible 0 s y} := hx
      rw [indicator_of_mem hx']
      exact anySide_point_mass_one q hx hX
    · have h0 (u : AnySideKeyFibre s.numLeaves ⟨s,i⟩) : x ∉ anySideKeyImage u :=
        fun hx' => hx (anySideKeyImage_subset_strict u hx')
      have hx' : x ∉ {y : Coordinates s | StrictAdmissible 0 s y} := hx
      simp only [indicator_of_notMem hx',indicator_of_notMem (h0 _),tsum_zero]
  · filter_upwards with x
    rw [ite_eq_right hS]
    have hEmpty (u : AnySideKeyFibre N ⟨s,i⟩) : anySideKeyImage u = ∅ :=
      anySideKeyImage_empty_of_size (N := N) (v := ⟨s,i⟩) hS u
    simp only [hEmpty,indicator_empty,tsum_zero]

/-- The candidate formed by the exact original finite forest law and
the independent uniform physical leaf has the literal original marked
finite code first marginal. -/
theorem finiteAnySideCandidateJoint_first_marginal (N : ℕ) (hN : 0 < N) :
    (finiteAnySideCandidateJoint N).map Prod.fst = markedCodeLaw 0 N :=
  finiteAnySideCandidateJoint_first_of_chart_density N hN (anySide_original_chart_density N)

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
