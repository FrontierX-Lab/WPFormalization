import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGLifetimeReadout

/-! The other part of the lifetime event in CLG Proposition 4 is a
large common exterior minimum. It follows from transience on the actual
plane lifetime marginal, before the label kernels are coupled. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.TangentCoding

private def planeTailsAbove (H : ℝ) (n : ℕ) : Set PlaneSnakeTransientLifetime :=
  {X | (∀ t ≤ -((n:ℝ)+1), H+1 ≤ X.val.val t) ∧
    (∀ t ≥ (n:ℝ)+1, H+1 ≤ X.val.val t)}

private theorem measurableSet_planeTailsAbove (H : ℝ) (n : ℕ) :
    MeasurableSet (planeTailsAbove H n) := by
  have hRead : Measurable (fun X : PlaneSnakeTransientLifetime => X.val.val) :=
    measurable_subtype_coe.comp measurable_subtype_coe
  change MeasurableSet ((fun X : PlaneSnakeTransientLifetime => X.val.val) ⁻¹'
    {X : C(ℝ, ℝ) | (∀ t ≤ -((n:ℝ)+1), H+1 ≤ X t) ∧
      (∀ t ≥ (n:ℝ)+1, H+1 ≤ X t)})
  apply hRead
  have he : {X : C(ℝ, ℝ) | (∀ t ≤ -((n:ℝ)+1), H+1 ≤ X t) ∧
      (∀ t ≥ (n:ℝ)+1, H+1 ≤ X t)} =
        (⋂ t : Iic (-((n:ℝ)+1)), {X : C(ℝ, ℝ) | H+1 ≤ X t}) ∩
        (⋂ t : Ici ((n:ℝ)+1), {X : C(ℝ, ℝ) | H+1 ≤ X t}) := by
    ext X
    simp
  rw [he]
  exact ((isClosed_iInter fun (t : Iic (-((n:ℝ)+1))) =>
    isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun (t : Ici ((n:ℝ)+1)) =>
        isClosed_le continuous_const (by fun_prop))).measurableSet

private theorem monotone_planeTailsAbove (H : ℝ) : Monotone (planeTailsAbove H) := by
  intro n m hnm X hX
  have hc : (n:ℝ) ≤ m := by exact_mod_cast hnm
  exact ⟨fun t ht => hX.1 t (by linarith),
    fun t ht => hX.2 t (by linarith)⟩

private theorem iUnion_planeTailsAbove (H : ℝ) : (⋃ n, planeTailsAbove H n) = univ := by
  ext X
  simp only [mem_iUnion,mem_univ,iff_true]
  obtain ⟨a,ha⟩ := eventually_atBot.mp (tendsto_atTop.mp X.property.1 (H+1))
  obtain ⟨b,hb⟩ := eventually_atTop.mp (tendsto_atTop.mp X.property.2 (H+1))
  obtain ⟨n,hn⟩ := exists_nat_ge (max (-a) b)
  refine ⟨n,fun t ht => ha t ?_,fun t ht => hb t ?_⟩
  · linarith only [lt_add_one (n:ℝ), (le_max_left (-a) b).trans hn,ht]
  · linarith only [lt_add_one (n:ℝ), (le_max_right (-a) b).trans hn,ht]

/-- Choose one positive deterministic end-window size at which the
plane's actual exterior minimum is above the prescribed level with
arbitrarily high probability. -/
theorem arbitrarily_high_mass_plane_lifetime_tail_minimum
    (ν : ProbabilityMeasure PlaneSnakeTransientLifetime) (H ε : ℝ)
    (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ a > (0:ℝ), 1-ε <
      ν.toMeasure.real {X | H < (clgPlaneLifetimeReadout a a X).2.2} := by
  have hMass : (⨆ n, ν.toMeasure (planeTailsAbove H n)) = 1 := by
    rw [← (monotone_planeTailsAbove H).measure_iUnion,
      iUnion_planeTailsAbove H,measure_univ]
  have hz : ENNReal.ofReal (1-ε) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).2 (by linarith)
  have hAsk : ENNReal.ofReal (1-ε) <
      ⨆ n, ν.toMeasure (planeTailsAbove H n) := hMass.symm ▸ hz
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp hAsk
  let a : ℝ := (n:ℝ)+1
  have ha : 0 < a := by positivity
  have hSub : planeTailsAbove H n ⊆ {X | H < (clgPlaneLifetimeReadout a a X).2.2} := by
    intro X hX
    change H < (clgPlaneLifetimeReadout a a X).2.2
    rw [clgPlaneLifetimeReadout_minimum a a ha ha]
    apply lt_of_lt_of_le (show H < H+1 by linarith)
    refine le_csInf ⟨X.val.val a,a,Or.inr self_mem_Ici,rfl⟩ ?_
    rintro _ ⟨t,ht,rfl⟩
    exact ht.elim (fun h => hX.1 t h) (fun h => hX.2 t h)
  refine ⟨a,ha,?_⟩
  have h := ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
    (measure_ne_top ν.toMeasure _) |>.mpr (hn.trans_le (measure_mono hSub))
  simpa only [Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr hε₁.le)] using h

end WP.V5.Brownian.TangentCoding
