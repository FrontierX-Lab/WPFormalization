import Papers.WP.Proof.RandomGeometry.V5BCNative.SmoothSubscale.Schedule

/-! ONE actual coupling sequence for every nonmonotone nonnegative little-o
radius, INCLUDING zero radii. The SAME smaller-ball isometry preserves
ambient metric, original area and smooth hyperbolic structures. -/
noncomputable section
set_option maxHeartbeats 4000000
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace WP.V5.Brownian.BC.SmoothSubscale
open Common VertexRoot StarFactor RootPrefixGluing RootPrefixGeometry PhysicalLabelCutoff GrowingPrefixTV
open FiniteUniformRootMark FiniteAnySidePriorProposal SelectedChildJoint SelectedChildTipExtension
open ResidualChildPrefixKernel WholePrefixCoupling RawRootDecorationTV PhysicalSubscale SmoothNativeBalls
open WP.Probability.SpineClassicalProposal WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements

theorem actual_subscale_smooth_physical_ball_couplings :
    ∃ σ : ℝ,0<σ ∧ ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
      (S : ClassicalSpineSource halfType) (r : ℕ → ℝ≥0),
      Tendsto (fun k : ℕ => (r k : ℝ)/Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ))) atTop (𝓝 0) →
      ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ),IsBrownianReal B νB →
        ∀ Z : ΩB → Path,AEMeasurable Z νB →
          (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
          ∃ (Q : ℕ → Measure CodeJoined) (A : ℕ → Set CodeJoined) (h : ℕ → ℕ),
            (∀ k,IsProbabilityMeasure (Q k) ∧
              (Q k).map (fun p => p.1.1.1)=markedCodeLaw 0 (k+1) ∧
              (Q k).map (fun p => dropCode p.1)=tipForestLaw (k+2) ∧
              (Q k).map Prod.snd=(infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability ∧
              (∀ᵐ p ∂Q k,FiniteMarkedForestRepresents p.1.1.1 p.1.1.2) ∧
              (∀ᵐ p ∂Q k,unmarkedTag p.1.2=selectedChildTag (jointCode (k+2) p.1.1.2)) ∧
              (Q k).real (originalMismatch (k+2) (h k))≤completeEventTV k+
                residualPrefixError (fun _ => h k) (k+2) ∧
              (∀ᵐ p ∂Q k,ForestCellSupport p.1.1.2 ∧ forestLeafCount p.1.1.2=k+2) ∧
              (∀ᵐ p ∂Q k,SampleBallComparison (k+2) (h k) p)) ∧
            (∀ k,MeasurableSet (A k)) ∧
            Tendsto (fun k => (Q k).real (A k)) atTop (𝓝 0) ∧
            ∀ᶠ k : ℕ in atTop,∀ᵐ p ∂Q k,p∉A k → SmoothPhysicalSuccess C F (r k) p := by
  classical
  obtain ⟨σ,hσ,K,_,hcouple⟩ := actual_alpha_two_thirds_smooth_physical_couplings
  refine ⟨σ,hσ,?_⟩
  intro C F S r hscale ΩB _ νB _ B hB Z hZ hreal
  choose W hW hs using (fun m => hcouple C F S (smallAlpha m) (smallAlpha_pos m) (smallAlpha_le_one m))
  have hstage (m : ℕ) : ∀ᶠ k : ℕ in atTop,
      (W m k).real (couplingFailure (twoThirds (smallAlpha m)) (smallAlpha m) (k+2)) ≤
          K*twoThirds (smallAlpha m)+smallAlpha m ∧
      (r k : ℝ) ≤ smallAlpha m*Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)) ∧
      (∀ᵐ p ∂W m k,p∉couplingFailure (twoThirds (smallAlpha m)) (smallAlpha m) (k+2) →
        SmoothPhysicalSuccess C F ⟨smallAlpha m*Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)),
          mul_nonneg (smallAlpha_pos m).le (Real.sqrt_nonneg _)⟩ p) := by
    obtain ⟨hf,hgood⟩ := hs m ΩB νB B hB Z hZ hreal
    have he := eventually_lt_of_limsup_lt
      (hf.trans_lt (lt_add_of_pos_right _ (smallAlpha_pos m)))
      (isBoundedUnder_of_eventually_le (.of_forall fun k => by let := (hW m k).1;exact measureReal_le_one))
    have hradius := (tendsto_order.mp hscale).2 (smallAlpha m) (smallAlpha_pos m)
    filter_upwards [he,hradius,hgood] with k hk hkr hgoodk
    refine ⟨hk.le,?_,hgoodk⟩
    exact (div_le_iff₀ (by positivity : 0<Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)))).mp hkr.le
  choose N hN using (fun m => eventually_atTop.mp (hstage m))
  let M := diagonalIndex N
  let Q : ℕ → Measure CodeJoined := fun k => W (M k) k
  let A : ℕ → Set CodeJoined := fun k => couplingFailure (twoThirds (smallAlpha (M k))) (smallAlpha (M k)) (k+2)
  let h : ℕ → ℕ := fun k => floorSqrtDepth (twoThirds (smallAlpha (M k))) (k+2)
  refine ⟨Q,A,h,?_,?_,?_,?_⟩
  · intro k
    obtain ⟨hp,hcode,hforest,hsource,hrep,hchild,hmismatch,hsupp,hcomp⟩ := hW (M k) k
    refine ⟨hp,hcode,hforest,hsource,hrep,hchild,?_,hsupp,hcomp⟩
    simpa only [residualPrefixError,residualPrefixCost,h] using hmismatch
  · exact fun k => measurableSet_couplingFailure _ _ _
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((smooth_stage_error_tendsto K).comp (diagonalIndex_tendsto N))
      (.of_forall fun _ => measureReal_nonneg)
    exact (diagonalIndex_bound N).mono fun k hk => (hN (M k) k hk).1
  · filter_upwards [diagonalIndex_bound N] with k hk
    obtain ⟨_,hradius,hgood⟩ := hN (M k) k hk
    filter_upwards [hgood] with p hp hsuccess
    exact smoothPhysicalSuccess_mono C F (r k) _ hradius p (hp hsuccess)

end WP.V5.Brownian.BC.SmoothSubscale
