import Papers.WP.Proof.Local.TwoRootKernelUpper.Ranks

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace WP.V5.Stage1.PairRootBudget
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex

/-- All finite boxes exhaust the SAME finite-dimensional physical edge
space, including rank zero. No null set is transported across a diagonal. -/
theorem ae_zero_of_all_physical_boxes {r:ℕ}(K:PositiveLengths r→ℝ≥0∞)
    (hK:∀N:ℕ,∀ᵐx:PositiveLengths r
      ∂positiveLengthMeasure.restrict (physicalBox r (N:ℝ)),K x=0):
    ∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,K x=0:=by
  have hm (N:ℕ):MeasurableSet (physicalBox r (N:ℝ)):=by
    change MeasurableSet {x:PositiveLengths r|∀e,x.val e≤(N:ℝ)}
    have he:{x:PositiveLengths r|∀e,x.val e≤(N:ℝ)}=
        ⋂e:Fin r,{x:PositiveLengths r|x.val e≤(N:ℝ)}:=by
      ext x
      simp
    rw [he]
    exact MeasurableSet.iInter (fun e=>measurableSet_le
      ((measurable_pi_apply e).comp measurable_subtype_coe) measurable_const)
  have hh (N:ℕ):∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,
      x∈physicalBox r (N:ℝ)→K x=0:=(ae_restrict_iff' (hm N)).mp (hK N)
  have ha:∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,
      ∀N:ℕ,x∈physicalBox r (N:ℝ)→K x=0:=ae_all_iff.mpr hh
  filter_upwards [ha] with x hx
  obtain ⟨N,hN⟩:=exists_nat_gt (∑e:Fin r,x.val e)
  apply hx N
  intro e
  exact (Finset.single_le_sum (fun i _=>(x.property i).le) (Finset.mem_univ e)).trans hN.le

end WP.V5.Stage1.PairRootBudget
