import Papers.WP.Proof.Spectral.CriticalMatching.Trials.LiftLinearity

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalTrials
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups
variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem compactCorePairs_zero : (0 : ActualOperator.H Γ × ActualOperator.H Γ) ∈
    ActualOperator.compactCorePairs Γ := by
  refine ⟨0,0,smoothSquareIntegrable_zero Γ,MemLp.zero,?_,?_,rfl,rfl⟩
  · simp [HasCompactSupport]
  · intro z
    exact positiveHyperbolicExpression_zero Γ z

theorem compactCorePairs_add (p q : ActualOperator.H Γ × ActualOperator.H Γ)
    (hp : p ∈ ActualOperator.compactCorePairs Γ) (hq : q ∈ ActualOperator.compactCorePairs Γ) :
    p+q ∈ ActualOperator.compactCorePairs Γ := by
  obtain ⟨u,v,hu,hv,hcu,he,hup,hvp⟩ := hp
  obtain ⟨w,z,hw,hz,hcw,hk,hwq,hzq⟩ := hq
  refine ⟨u+w,v+z,smoothSquareIntegrable_add Γ u w hu hw,hv.add hz,hcu.add hcw,?_,?_,?_⟩
  · intro a
    rw [positiveHyperbolicExpression_add Γ u w hu hw,he a,hk a]
    rfl
  · change (hu.2.add hw.2).toLp (u+w) = p.1+q.1
    rw [MemLp.toLp_add hu.2 hw.2,hup,hwq]
  · change (hv.add hz).toLp (v+z) = p.2+q.2
    rw [MemLp.toLp_add hv hz,hvp,hzq]

theorem compactCorePairs_smul (c : ℂ) (p : ActualOperator.H Γ × ActualOperator.H Γ)
    (hp : p ∈ ActualOperator.compactCorePairs Γ) : c • p ∈ ActualOperator.compactCorePairs Γ := by
  obtain ⟨u,v,hu,hv,hcu,he,hup,hvp⟩ := hp
  refine ⟨c • u,c • v,smoothSquareIntegrable_smul Γ c u hu,hv.const_smul c,hcu.smul_left,?_,?_,?_⟩
  · intro z
    rw [positiveHyperbolicExpression_smul Γ c u hu,he z]
    rfl
  · change (hu.2.const_smul c).toLp (c • u) = c • p.1
    rw [MemLp.toLp_const_smul c hu.2,hup]
  · change (hv.const_smul c).toLp (c • v) = c • p.2
    rw [MemLp.toLp_const_smul c hv,hvp]

/-- The actual generating SET is already linear. This proves that every
finite-span core pair has ONE genuine smooth compact raw representative. -/
theorem compactCoreGraph_mem_iff (p : ActualOperator.H Γ × ActualOperator.H Γ) :
    p ∈ ActualOperator.compactCoreGraph Γ ↔ p ∈ ActualOperator.compactCorePairs Γ := by
  let K : Submodule ℂ (ActualOperator.H Γ × ActualOperator.H Γ) :=
    { carrier := ActualOperator.compactCorePairs Γ
      zero_mem' := compactCorePairs_zero Γ
      add_mem' := compactCorePairs_add Γ _ _
      smul_mem' := compactCorePairs_smul Γ }
  constructor
  · intro hp
    exact (Submodule.span_le.mpr (show ActualOperator.compactCorePairs Γ ⊆ K from fun _ h => h)) hp
  · intro hp
    exact Submodule.subset_span hp

end WP.V5.Stage1.CriticalTrials
