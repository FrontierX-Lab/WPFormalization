import Papers.WP.Proof.RandomGeometry.V5BCNative.RandomLengthMinimum.JointLaw

/-! OWN random-finite-length threshold bound. The joint law may depend
arbitrarily on the labels; only its EXACT genuine Source marginal is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace WP.V5.Brownian.BC.RandomLengthMinimum
open WP.Probability WP.Probability.SpineClassicalProposal Common OriginalSourceFCLT PathMinimum

theorem actual_source_joint_finite_length_minimum_bound :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (θ : SpineType) (S : ClassicalSpineSource θ)
        (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Ω → Spine θ.val), Measurable X → μ.map X=S.probability →
        ∀ D : Ω → ℝ, Measurable D →
        ∀ h : ℕ → ℕ, Tendsto h atTop atTop →
        ∀ (c : ℕ → ℝ) (b : ℝ), Tendsto c atTop (𝓝 b) → 0≤b →
        ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ), IsBrownianReal B νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
          limsup (fun n : ℕ => μ {ω | ∀ k≤h n,
            -c n-2*D ω/Real.sqrt (h n : ℝ)≤
              trajectoryLabel (X ω).val k/Real.sqrt (h n : ℝ)}) atTop ≤
                ENNReal.ofReal (Real.sqrt (2/Real.pi)*(b/σ)) := by
  obtain ⟨σ,hσ,hLaw⟩ := actual_source_joint_minimum_shift_law
  refine ⟨σ,hσ,?_⟩
  intro θ S Ω _ μ _ X hX hmap D hD h hh c b hc hb ΩB _ νB _ B hB Z hZ hr
  have hm (n : ℕ) : Measurable (fun ω : Ω => pathInf (sourceLabelPath (h n) (X ω).val)) :=
    measurable_pathInf.comp ((measurable_sourceLabelPath (h n)).comp (measurable_subtype_coe.comp hX))
  have hY (n : ℕ) : AEMeasurable (fun ω : Ω => pathInf (sourceLabelPath (h n) (X ω).val)+
      2*D ω/Real.sqrt (h n : ℝ)+c n) μ :=
    (((hm n).add ((measurable_const.mul hD).div_const _)).add_const _).aemeasurable
  have hV : AEMeasurable (fun ω => pathInf (Z ω)+b) νB :=
    (measurable_pathInf.comp_aemeasurable hZ).add_const _
  have hd := (lawConverges_iff_tendstoInDistribution _ _ _ _ hY hV).mp
    (hLaw θ S Ω μ X hX hmap D hD h hh c b hc ΩB νB B hB Z hZ hr)
  have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hd.tendsto
    (isClosed_Ici : IsClosed (Ici (0 : ℝ)))
  change limsup (fun n : ℕ => μ.map (fun ω => pathInf (sourceLabelPath (h n) (X ω).val)+
    2*D ω/Real.sqrt (h n : ℝ)+c n) (Ici (0 : ℝ))) atTop ≤
      νB.map (fun ω => pathInf (Z ω)+b) (Ici (0 : ℝ)) at hp
  simp only [Measure.map_apply_of_aemeasurable (hY _) measurableSet_Ici,
    Measure.map_apply_of_aemeasurable hV measurableSet_Ici] at hp
  have he (n : ℕ) :
      (fun ω => pathInf (sourceLabelPath (h n) (X ω).val)+
        2*D ω/Real.sqrt (h n : ℝ)+c n) ⁻¹' Ici (0 : ℝ)=
        {ω | ∀ k≤h n, -c n-2*D ω/Real.sqrt (h n : ℝ)≤
          trajectoryLabel (X ω).val k/Real.sqrt (h n : ℝ)} := by
    ext ω
    change (0≤pathInf (sourceLabelPath (h n) (X ω).val)+
      2*D ω/Real.sqrt (h n : ℝ)+c n) ↔ _
    simp only [Set.mem_ofPred_eq]
    rw [←sourceLabelPath_inf_ge_iff]
    constructor <;> intro hw <;> linarith
  have hs : -σ*(b/σ)= -b := by
    rw [neg_mul,mul_div_cancel₀ _ (ne_of_gt hσ)]
  have heB : (fun ω => pathInf (Z ω)+b) ⁻¹' Ici (0 : ℝ) =ᵐ[νB]
      {ω | ∀ t : ℝ≥0, t≤1 → -(b/σ)≤B t ω} := by
    filter_upwards [hr] with ω hω
    have hi := scaled_pathInf_ge_iff σ hσ (Z ω) (fun t => B t ω) hω (b/σ)
    rw [hs] at hi
    apply propext
    change (0≤pathInf (Z ω)+b) ↔ _
    exact (show (0≤pathInf (Z ω)+b) ↔ -b≤pathInf (Z ω) from by
      constructor <;> intro hw <;> linarith).trans hi
  rw [show (fun n : ℕ => μ ((fun ω => pathInf (sourceLabelPath (h n) (X ω).val)+
    2*D ω/Real.sqrt (h n : ℝ)+c n) ⁻¹' Ici (0 : ℝ)))=
    (fun n : ℕ => μ {ω | ∀ k≤h n, -c n-2*D ω/Real.sqrt (h n : ℝ)≤
      trajectoryLabel (X ω).val k/Real.sqrt (h n : ℝ)}) from funext fun n => congrArg μ (he n),
    measure_congr heB] at hp
  apply hp.trans
  rw [←ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal
    (WP.V5.Brownian.Classical.brownian_minimum_reflection νB B hB (b/σ) (div_nonneg hb hσ.le)).2

end WP.V5.Brownian.BC.RandomLengthMinimum
