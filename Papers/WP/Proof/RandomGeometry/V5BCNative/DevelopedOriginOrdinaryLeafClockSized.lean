import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginActualDistanceClock
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginContourReflection

/-! The original physical distance and uniform time laws in the
ordinary orientation used by the finite Brownian limit. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

open MeasureTheory Set Filter ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups unitInterval Topology ENNReal ProbabilityTheory

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw WPQStarClassCoupling
open WP.V5.Brownian WP.V5.Brownian.Classical.ConditionalTransport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BallBorel

attribute [local irreducible] nearestLeafTime nearestLeafIndex actualFiniteContourLeaf

/-- The same physical contour clock supplies both original leaf
estimates in the ordinary orientation and on the full-area law. -/
theorem actual_finite_origin_Y13_ordinary_leaf_transfer_along_sizes
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop)
    (F : ClassicalFiniteGeometrySource)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hTreeLaw : ∀ n, 0 < size n → (P n).map (tree n) = strictFiniteBCTreeLaw (size n))
    {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (coupled : ℕ → Θ → StrictFiniteTree 0) (hCoupled : ∀ n, Measurable (coupled n))
    (hCoupledLaw : ∀ n, 0 < size n → Q.map (coupled n) = strictFiniteBCTreeLaw (size n))
    (heightLimit : Θ → C(I,ℝ))
    (hHeight : ∀ᵐ w ∂Q, Tendsto (fun n => finiteNormalizedContourHeight (coupled n w).val)
      atTop (𝓝 (heightLimit w))) :
    ∃ time : StrictFiniteTree 0 × ℍ → I, ∃ hTime : Measurable time,
      let Γ n := finiteCofiniteGroup F ∘ tree n
      let hΓ n := (measurable_finiteCofiniteGroup F).comp (hTree n)
      let times n (ω : Ω n) := actualFiniteContourLeafTimes (size n) (tree n ω)
      let contourTime n (q : Ω n × ℍ) := time (tree n q.1,q.2)
      let ρ n := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
      let _ : ∀ n, IsMarkovKernel (ρ n) := fun n =>
        fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (times n)
          (fun j => (measurable_actualFiniteContourLeafTimes (size n) j).comp (hTree n)) (contourTime n)
          (hTime.comp (((hTree n).comp measurable_fst).prodMk measurable_snd))
      WeakInProbabilityToUniform P (fun n => (ρ n).fst) ∧
      ∀ ε > (0:ℝ), Tendsto (fun n : ℕ => (P n ⊗ₘ ρ n) {w | ε < ((size n:ℝ)+1)^(-(1/4):ℝ) *
        orbitDistance (Γ n w.1).val w.2.2 (actualFiniteContourLeaf (size n) (tree n w.1) w.2.1)})
        atTop (𝓝 0) := by
  obtain ⟨f,hf,_,h75,h74,_⟩ := actual_finite_origin_Y13_physical_leaf_errors_along_sizes
    P size hSizes F tree hTree hTreeLaw Q coupled hCoupled hCoupledLaw heightLimit hHeight
  let time (p : StrictFiniteTree 0 × ℍ) := developedContourTime (finiteOriginIndexedContourAbscissa f p.1)
    (((finiteOriginUnitFrame p.1 (F.realize p.1))⁻¹) • finiteOriginLift F p).re
  have hTime : Measurable time := measurable_finiteOriginContourTime F (finiteOriginIndexedContourAbscissa f)
    (fun t => (finiteOriginIndexedContourAbscissa_strictMono f t).monotone)
    (measurable_finiteOriginIndexedContourAbscissa hf)
  refine ⟨unitInterval.symm ∘ time,unitInterval.measurable_symm.comp hTime,?_⟩
  intro Γ hΓ times contourTime ρ hMark
  let oppositeTimes n (ω : Ω n) := actualOppositeContourLeafTimes (size n) (tree n ω)
  let oppositeTime n (q : Ω n × ℍ) := time (tree n q.1,q.2)
  have hOppositeTimes (n : ℕ) (i : Fin (size n+1)) : Measurable (fun ω => oppositeTimes n ω i) :=
    (measurable_actualOppositeContourLeafTimes (size n) i).comp (hTree n)
  have hOppositeTime (n : ℕ) : Measurable (oppositeTime n) :=
    hTime.comp (((hTree n).comp measurable_fst).prodMk measurable_snd)
  let κ n := fullAreaLeafTimeKernel (Γ n) (hΓ n) (oppositeTimes n) (oppositeTime n)
  let _ (n : ℕ) : IsMarkovKernel (κ n) :=
    fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (oppositeTimes n)
      (hOppositeTimes n) (oppositeTime n) (hOppositeTime n)
  let r (p : I × ℍ) := (unitInterval.symm p.1,p.2)
  have hr : Measurable r := (unitInterval.measurable_symm.comp measurable_fst).prodMk measurable_snd
  have he (n : ℕ) : ρ n = (κ n).map r := by
    have hEq : times n = fun ω i => unitInterval.symm (oppositeTimes n ω i) := by
      funext ω i
      change actualFiniteContourLeafTimes (size n) (tree n ω) i =
        unitInterval.symm (unitInterval.symm (actualFiniteContourLeafTimes (size n) (tree n ω) i))
      rw [unitInterval.symm_symm]
    change fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (unitInterval.symm ∘ oppositeTime n) = _
    rw [hEq]
    exact fullAreaLeafTimeKernel_reflect (Γ n) (hΓ n)
      (oppositeTimes n) (hOppositeTimes n) (oppositeTime n) (hOppositeTime n)
  let _ (n : ℕ) : IsMarkovKernel ((κ n).fst.map unitInterval.symm) :=
    Kernel.IsMarkovKernel.map _ unitInterval.measurable_symm
  have hWeak := weakInProbabilityToUniform_interval_reflect P (fun n => (κ n).fst) h75
  constructor
  · intro U hU
    apply (hWeak U hU).congr
    intro n
    congr 1
    ext ω
    change realLaw ((κ n).fst.map unitInterval.symm) ω ∉ U ↔ realLaw ((ρ n).fst) ω ∉ U
    have hEq : realLaw ((κ n).fst.map unitInterval.symm) ω = realLaw ((ρ n).fst) ω := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [realLaw,ProbabilityMeasure.toMeasure_map]
      change Measure.map ((↑) : I → ℝ) (((κ n).fst.map unitInterval.symm) ω) =
        Measure.map ((↑) : I → ℝ) ((ρ n).fst ω)
      rw [he n,leaf_kernel_reflection_fst]
    rw [hEq]
  · intro ε hε
    apply (h74 ε hε).congr
    intro n
    let A : Set (Ω n × (I × ℍ)) := {w | ε < ((size n:ℝ)+1)^(-(1/4):ℝ) *
      orbitDistance (Γ n w.1).val w.2.2 (actualFiniteContourLeaf (size n) (tree n w.1) w.2.1)}
    have hRead : Measurable (fun w : Ω n × (I × ℍ) =>
        actualFiniteContourLeaf (size n) (tree n w.1) w.2.1) :=
      (measurable_actualFiniteContourLeaf (size n)).comp (((hTree n).comp measurable_fst).prodMk measurable_snd.fst)
    have hGroup : Measurable (fun w : Ω n × (I × ℍ) => (Γ n w.1).val) :=
      measurable_subtype_coe.comp ((hΓ n).comp measurable_fst)
    have hDist : Measurable (fun w : Ω n × (I × ℍ) =>
        orbitDistance (Γ n w.1).val w.2.2 (actualFiniteContourLeaf (size n) (tree n w.1) w.2.1)) :=
      measurable_orbitDistance_of_measurable hGroup measurable_snd.snd hRead
    have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_const.mul hDist)
    have hMap : Measurable (fun w : Ω n × (I × ℍ) => (w.1,r w.2)) :=
      measurable_fst.prodMk (hr.comp measurable_snd)
    change _ = (P n ⊗ₘ ρ n) A
    rw [he n,leaf_kernel_joint_reflection_map,Measure.map_apply hMap hA]
    rfl

end WP.V5.Brownian.BC
