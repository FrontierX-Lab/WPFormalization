import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalLabelCutoff.Probability

/-! Explicit measurable failure event and genuine actual ball equality on
its complement. The real cemetery is included in the failure event. -/
noncomputable section
open MeasureTheory Set Filter
namespace WP.V5.Brownian.BC.PhysicalLabelCutoff
open Common VertexRoot StarFactor RootPrefixGluing RootPrefixGeometry GrowingPrefixTV
open FiniteUniformRootMark SelectedChildJoint SelectedChildTipExtension ResidualChildPrefixKernel
open StarPrefixCarrier
open WP.V5.Brownian.BC.Geometry

def rootCemetery : Set RootSourcePair := {p | p.1=Sum.inl ()}

lemma measurableSet_rootCemetery : MeasurableSet rootCemetery :=
  measurable_fst (measurableSet_singleton _)

lemma rootSourceLaw_cemetery (S : ClassicalSpineSource halfType) : rootSourceLaw S rootCemetery=0 := by
  let : IsProbabilityMeasure (S.probability : Measure (Spine (Real.pi/2))) := S.isProbability
  let : IsProbabilityMeasure (S.probability : Measure (Spine halfType.val)) := S.isProbability
  have he : rootCemetery=({Sum.inl ()} ×ˢ univ) := by ext p;simp [rootCemetery]
  rw [he]
  unfold rootSourceLaw
  have hprod := Measure.prod_prod (μ := infiniteCompleteDecorationLaw.map
    (Sum.inr : CompleteDecoration → CompleteWithCemetery))
    (ν := (S.probability : Measure (Spine (Real.pi/2)))) {Sum.inl ()} univ
  erw [hprod,Measure.map_apply measurable_inr (measurableSet_singleton _)]
  have hpre : (Sum.inr : CompleteDecoration → CompleteWithCemetery) ⁻¹' {Sum.inl ()}=∅ := by
    ext x;simp
  rw [hpre,measure_empty,zero_mul]

def couplingFailure (δ α : ℝ) (n : ℕ) : Set CodeJoined :=
  (originalMismatch n (floorSqrtDepth δ n) ∪ Prod.snd ⁻¹' noNegativeCut δ α n) ∪
    Prod.snd ⁻¹' rootCemetery

lemma measurableSet_couplingFailure (δ α : ℝ) (n : ℕ) : MeasurableSet (couplingFailure δ α n) :=
  ((measurableSet_originalMismatch n _).union
    ((measurableSet_noNegativeCut δ α n).preimage measurable_snd)).union
    (measurableSet_rootCemetery.preimage measurable_snd)

def BallMatch (r : ℝ) (hr : 0<r) (p : CodeJoined) : Prop :=
  ∃ C : CompleteDecoration,p.2.1=Sum.inr C ∧
    ∀ (GF : GraftMetricRegularity (finiteGraftedData p.1.1.2))
      (GI : GraftMetricRegularity (infiniteGraftedData (attachSource C p.2.2))),
    ∃ e : ↥(Metric.closedBall (graftedAreaRoot (finiteGraftedData p.1.1.2) GF) r) ≃ᵢ
        ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData (attachSource C p.2.2)) GI) r),
      e ⟨graftedAreaRoot (finiteGraftedData p.1.1.2) GF,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩=
        ⟨graftedAreaRoot (infiniteGraftedData (attachSource C p.2.2)) GI,by
          simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩ ∧
      MeasurePreserving e ((graftedArea (finiteGraftedData p.1.1.2) GF).comap
        (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (finiteGraftedData p.1.1.2) GF) r) →
          GraftedSurface (finiteGraftedData p.1.1.2) GF))
        ((graftedArea (infiniteGraftedData (attachSource C p.2.2)) GI).comap
          (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData (attachSource C p.2.2)) GI) r) →
            GraftedSurface (infiniteGraftedData (attachSource C p.2.2)) GI))

lemma actual_success_ballMatch (δ α : ℝ) (n : ℕ) (hn : 0<n) (hα : 0<α)
    (hdepth : cutoffDepth δ n<floorSqrtDepth δ n) (p : CodeJoined)
    (hcomp : SampleBallComparison n (floorSqrtDepth δ n) p)
    (hp : p∉couplingFailure δ α n) :
    BallMatch (α*Real.sqrt (Real.sqrt (n : ℝ)))
      (mul_pos hα (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn)))) p := by
  classical
  have hgood : p∉originalMismatch n (floorSqrtDepth δ n) := fun h => hp (Or.inl (Or.inl h))
  have hbad : ¬∀ k≤cutoffDepth δ n,
      -6*α*Real.sqrt (Real.sqrt (n : ℝ))-2*rootCutLength p.2.1≤trajectoryLabel p.2.2.val k :=
    fun h => hp (Or.inl (Or.inr h))
  push Not at hbad
  obtain ⟨k,hk,hneg⟩ := hbad
  cases hC : p.2.1 with
  | inl u =>
    cases u
    exact False.elim (hp (Or.inr hC))
  | inr C =>
    refine ⟨C,hC,?_⟩
    intro GF GI
    have hNeg : trajectoryLabel p.2.2.val k <
        -6*(α*Real.sqrt (Real.sqrt (n : ℝ)))-
          2*DecorationPath.cutLength ⟨C.1,(C.2.1.1,C.2.1.2,C.2.2.1)⟩ := by
      rw [hC,rootCutLength_live] at hneg
      dsimp only [completeCutLength] at hneg
      convert hneg using 1;ring
    exact hcomp C hC hgood k (hk.trans_lt hdepth) _
      (mul_pos hα (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn)))) hNeg GF GI

/-- The original failure event computed with the exact selected shared path. -/
def couplingFailureAtRouteLength (δ α : ℝ) (n : ℕ) : Set CodeJoined :=
  (originalMismatch n (floorSqrtDepth δ n) ∪ Prod.snd ⁻¹' noNegativeCutAtRouteLength δ α n) ∪
    Prod.snd ⁻¹' rootCemetery

lemma measurableSet_couplingFailureAtRouteLength (δ α : ℝ) (n : ℕ) :
    MeasurableSet (couplingFailureAtRouteLength δ α n) :=
  ((measurableSet_originalMismatch n _).union
    ((measurableSet_noNegativeCutAtRouteLength δ α n).preimage measurable_snd)).union
    (measurableSet_rootCemetery.preimage measurable_snd)


/-- An error at the exact length is covered by the older envelope bound on
the same original sample. The matched decoration is read from its graph. -/
lemma actual_route_length_failure_implies_envelope_failure (δ α : ℝ) (n : ℕ)
    (p : CodeJoined) (hs : forestLeafCount p.1.1.2 = n)
    (hchild : unmarkedTag p.1.2 = selectedChildTag (jointCode n p.1.1.2))
    (hsupp : ForestCellSupport p.1.1.2)
    (hp : p ∈ couplingFailureAtRouteLength δ α n) : p ∈ couplingFailure δ α n := by
  classical
  by_cases hgood : p ∈ originalMismatch n (floorSqrtDepth δ n)
  · exact Or.inl (Or.inl hgood)
  cases hC : p.2.1 with
  | inl u =>
    cases u
    exact Or.inr hC
  | inr C =>
    rcases hp with (hm | hmin) | hcem
    · exact False.elim (hgood hm)
    · obtain ⟨q,_,_,hrestore,_,_,_,_,_⟩ :=
        actual_good_prefix_representation n (floorSqrtDepth δ n) p C hC hs hchild hgood
      have hCell : BlobPatchCell C.1 C.2.1.1 :=
        (show ForestCellSupport (finiteSeed (attachSource C p.2.2) (forgetTip q)) from
          hrestore.symm ▸ hsupp).1
      have hLength : rootDecorationRouteLength p.2.1 ≤ rootCutLength p.2.1 := by
        rw [hC]
        exact (DecorationPath.actual_decorationRouteLength_bounds C.1 C.2.1.1 C.2.1.2 hCell.2.2 C.2.2.1).2
      refine Or.inl (Or.inr ?_)
      intro k hk
      change ∀ j≤cutoffDepth δ n,
        -6*α*Real.sqrt (Real.sqrt (n : ℝ))-2*rootDecorationRouteLength p.2.1 ≤
          trajectoryLabel p.2.2.val j at hmin
      change -6*α*Real.sqrt (Real.sqrt (n : ℝ))-2*rootCutLength p.2.1 ≤
        trajectoryLabel p.2.2.val k
      linarith only [hmin k hk,hLength]
    · exact Or.inr hcem

end WP.V5.Brownian.BC.PhysicalLabelCutoff
