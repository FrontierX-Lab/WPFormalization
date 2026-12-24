import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalSubscale.Success

/-! A SINGLE actual coupling sequence for arbitrary nonmonotone positive
sub-quarter-power radii, by a proved slow diagonal schedule. No desired
law or convergence statement is a structure field. -/
noncomputable section
set_option maxHeartbeats 4000000
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace WP.V5.Brownian.BC.PhysicalSubscale
open Common VertexRoot StarFactor RootPrefixGluing RootPrefixGeometry PhysicalLabelCutoff GrowingPrefixTV
open FiniteUniformRootMark FiniteAnySidePriorProposal SelectedChildJoint SelectedChildTipExtension
open ResidualChildPrefixKernel WholePrefixCoupling
open WP.Probability.SpineClassicalProposal WP.V5.Brownian.BC.Geometry

def smallAlpha (m : ℕ) : ℝ := 1/((m : ℝ)+1)

lemma smallAlpha_pos (m : ℕ) : 0<smallAlpha m := by unfold smallAlpha;positivity

lemma smallAlpha_le_one (m : ℕ) : smallAlpha m ≤ 1 := by
  unfold smallAlpha
  exact (div_le_one (by positivity)).mpr (by have h := Nat.cast_nonneg (α := ℝ) m;linarith)

lemma smallAlpha_tendsto : Tendsto smallAlpha atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- All original marginals are retained at EVERY native size. Radius may
oscillate arbitrarily; only strict positivity and its actual little-o
ratio are assumed. N=k+1, total n=k+2, exactly as in the paper. -/
theorem actual_subscale_physical_ball_couplings :
    ∃ σ : ℝ,0<σ ∧ ∀ (_F : ClassicalFiniteGeometrySource) (S : ClassicalSpineSource halfType)
      (r : ℕ → ℝ) (hr : ∀ k,0<r k),
      Tendsto (fun k : ℕ => r k/Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ))) atTop (𝓝 0) →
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
              (∀ᵐ p ∂Q k,ForestCellSupport p.1.1.2 ∧ forestLeafCount p.1.1.2=k+2) ∧
              (∀ᵐ p ∂Q k,SampleBallComparison (k+2) (h k) p)) ∧
            (∀ k,MeasurableSet (A k)) ∧
            Tendsto (fun k => (Q k).real (A k)) atTop (𝓝 0) ∧
            ∀ᶠ k : ℕ in atTop,∀ᵐ p ∂Q k,p∉A k → BallMatch (r k) (hr k) p := by
  classical
  obtain ⟨σ,hσ,K,_,hcouple⟩ := actual_alpha_two_thirds_physical_ball_couplings
  refine ⟨σ,hσ,?_⟩
  intro F S r hr hscale ΩB _ νB _ B hB Z hZ hreal
  choose W hW hs using (fun m => hcouple F S (smallAlpha m) (smallAlpha_pos m) (smallAlpha_le_one m))
  have hstage (m : ℕ) : ∀ᶠ k : ℕ in atTop,
      (W m k).real (couplingFailure (twoThirds (smallAlpha m)) (smallAlpha m) (k+2)) ≤ 
          K*twoThirds (smallAlpha m)+smallAlpha m ∧
      cutoffDepth (twoThirds (smallAlpha m)) (k+2)<floorSqrtDepth (twoThirds (smallAlpha m)) (k+2) ∧
      r k ≤ smallAlpha m*Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)) := by
    have hf := (hs m ΩB νB B hB Z hZ hreal).1
    have he := eventually_lt_of_limsup_lt
      (hf.trans_lt (lt_add_of_pos_right _ (smallAlpha_pos m)))
      (isBoundedUnder_of_eventually_le (.of_forall fun k => by let := (hW m k).1;exact measureReal_le_one))
    have hd := (tendsto_add_atTop_nat 2).eventually
      (cutoffDepth_strictly_inside (twoThirds (smallAlpha m)) (twoThirds_pos _ (smallAlpha_pos m)))
    have hradius := (tendsto_order.mp hscale).2 (smallAlpha m) (smallAlpha_pos m)
    filter_upwards [he,hd,hradius] with k hk hkd hkr
    refine ⟨hk.le,hkd,?_⟩
    exact (div_le_iff₀ (by positivity : 0<Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)))).mp hkr.le
  choose N hN using (fun m => eventually_atTop.mp (hstage m))
  let M := diagonalIndex N
  let Q : ℕ → Measure CodeJoined := fun k => W (M k) k
  let A : ℕ → Set CodeJoined := fun k => couplingFailure (twoThirds (smallAlpha (M k))) (smallAlpha (M k)) (k+2)
  let h : ℕ → ℕ := fun k => floorSqrtDepth (twoThirds (smallAlpha (M k))) (k+2)
  refine ⟨Q,A,h,?_,?_,?_,?_⟩
  · intro k
    obtain ⟨hp,hcode,hforest,hsource,hrep,hchild,_,hsupp,hcomp⟩ := hW (M k) k
    exact ⟨hp,hcode,hforest,hsource,hrep,hchild,hsupp,hcomp⟩
  · exact fun k => measurableSet_couplingFailure _ _ _
  · have he : Tendsto (fun m : ℕ => K*twoThirds (smallAlpha m)+smallAlpha m) atTop (𝓝 0) := by
      have hh := ((smallAlpha_tendsto.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 2/3))).const_mul K).add
        smallAlpha_tendsto
      simpa only [twoThirds,Real.zero_rpow (by norm_num : (2:ℝ)/3≠0),mul_zero,zero_add] using hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (he.comp (diagonalIndex_tendsto N)) (.of_forall fun _ => measureReal_nonneg)
    exact (diagonalIndex_bound N).mono fun k hk => (hN (M k) k hk).1
  · filter_upwards [diagonalIndex_bound N] with k hk
    obtain ⟨_,hd,hradius⟩ := hN (M k) k hk
    obtain ⟨_,_,_,_,_,_,_,_,ha⟩ := hW (M k) k
    filter_upwards [ha] with p hp hgood
    exact actual_success_smaller_ballMatch _ _ (k+2) (r k) (hr k) hradius hd p hp hgood

end WP.V5.Brownian.BC.PhysicalSubscale
