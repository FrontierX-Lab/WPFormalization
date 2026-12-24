import Papers.WP.Proof.RandomGeometry.V5BCNative.BCContinuousSpatialMeshTightness
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCContinuousPathJointEvaluationVectors

/-! Finite-dimensional convergence controls the value at the initial
time. The interpolated labels themselves need not be anchored at zero. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal unitInterval Topology

namespace WP.V5.Brownian.BC.SpatialTransfer
open OrdinaryOffspring

local instance labelBorel : MeasurableSpace C(I, ℝ) := borel _
local instance labelSpace : BorelSpace C(I, ℝ) := ⟨rfl⟩

theorem tight_range {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] {μ : ProbabilityMeasure E}
    {P : ℕ → ProbabilityMeasure E} (h : Tendsto P atTop (𝓝 μ)) :
    IsTightMeasureSet (range fun n => (P n : Measure E)) := by
  apply (isTightMeasureSet_of_isCompact_closure h.isCompact_insert_range.closure).subset
  rintro _ ⟨n,rfl⟩
  exact ⟨P n,mem_insert_of_mem _ (mem_range_self n),rfl⟩

def centered (x : C(I, ℝ)) : C(I, ℝ) :=
  x - ContinuousMap.const I (x spatialMeshTimeZero)

theorem continuous_centered : Continuous centered := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(I, ℝ) × I => z.1 z.2 - z.1 spatialMeshTimeZero)
  fun_prop

private def restore (z : ℝ × C(I, ℝ)) : C(I, ℝ) := ContinuousMap.const I z.1 + z.2

private theorem continuous_restore : Continuous restore := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (ℝ × C(I, ℝ)) × I => z.1.1 + z.1.2 z.2)
  fun_prop

theorem restore_tight (P : ℕ → ProbabilityMeasure C(I, ℝ))
    (h₀ : IsTightMeasureSet (range fun n =>
      ((P n).map (fun f => f spatialMeshTimeZero) : Measure ℝ)))
    (hc : IsTightMeasureSet (range fun n => ((P n).map centered : Measure C(I, ℝ)))) :
    IsTightMeasureSet (range fun n => (P n : Measure C(I, ℝ))) := by
  let F (x : C(I, ℝ)) := (x spatialMeshTimeZero,centered x)
  have hF : Measurable F :=
    ((continuous_eval_const spatialMeshTimeZero).prodMk continuous_centered).measurable
  let Q (n : ℕ) : Measure (ℝ × C(I, ℝ)) := (P n).toMeasure.map F
  have ht : IsTightMeasureSet (range Q) := by
    apply IsTightMeasureSet.prodMk
    · apply h₀.subset
      rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
      exact ⟨n,(Measure.map_map measurable_fst hF).symm⟩
    · apply hc.subset
      rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
      exact ⟨n,(Measure.map_map measurable_snd hF).symm⟩
  apply (ht.map continuous_restore).subset
  rintro _ ⟨n,rfl⟩
  refine ⟨Q n,mem_range_self n,?_⟩
  have he : restore ∘ F = id := by
    ext f s
    simp [restore,F,centered]
  rw [show Q n = (P n).toMeasure.map F from rfl,
    Measure.map_map continuous_restore.measurable hF,he,Measure.map_id]

theorem label_start_tight (P : ℕ → ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)))
    (Q : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)))
    (h : ∀ J : Finset I, Tendsto (fun n => (P n).map (continuousPathJointEvaluationVector J))
      atTop (𝓝 (Q.map (continuousPathJointEvaluationVector J)))) :
    IsTightMeasureSet (range fun n => (((P n).map Prod.snd).map
      (fun f => f spatialMeshTimeZero) : Measure ℝ)) := by
  classical
  let J : Finset I := {spatialMeshTimeZero}
  let i : J ⊕ J := .inr ⟨spatialMeshTimeZero,Finset.mem_singleton_self _⟩
  let proj (x : EuclideanSpace ℝ (J ⊕ J)) := x i
  have hp : Continuous proj := PiLp.continuous_apply 2 (fun _ => ℝ) i
  have ht := tight_range (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (h J) hp)
  apply ht.subset
  rintro _ ⟨n,rfl⟩
  refine ⟨n,?_⟩
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hp.measurable (continuous_continuousPathJointEvaluationVector J).measurable,
    Measure.map_map (continuous_eval_const spatialMeshTimeZero).measurable measurable_snd]
  rfl

def spatialTail {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (F : ∀ n, Ω n → C(I, ℝ)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∃ S : Set (Ω n),
    (μ n : Measure (Ω n)) Sᶜ ≤ ENNReal.ofReal δ ∧
    ∀ (k : ℕ) (i : Fin (32^k)) (v : ℝ), 0 < v →
      (μ n : Measure (Ω n)) (S ∩ {x | v ≤ |F n x (spatialMeshTime k (i.val + 1)) -
        F n x (spatialMeshTime k i.val)|}) ≤ ENNReal.ofReal (C * (1 / 2 : ℝ)^(12*k) / v^24)

theorem label_center_tight {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (F : ∀ n, Ω n → C(I, ℝ))
    (hF : ∀ n, Measurable (F n)) (h : spatialTail μ F) :
    IsTightMeasureSet (range fun n => (((μ n).map (F n)).map centered : Measure C(I, ℝ))) := by
  have ht : spatialTail μ (fun n => centered ∘ F n) := by
    simpa only [spatialTail,Function.comp_apply,centered,ContinuousMap.sub_apply,
      ContinuousMap.const_apply,sub_sub_sub_cancel_right] using h
  have hc := continuousSpatial_path_tight_map_of_eventual_good_event μ
    (fun n => centered ∘ F n) (fun n => continuous_centered.measurable.comp (hF n))
    (fun n => Eventually.of_forall fun x => by simp [centered]) ht
  apply hc.subset
  rintro _ ⟨n,rfl⟩
  exact ⟨n,(Measure.map_map continuous_centered.measurable (hF n)).symm⟩

end WP.V5.Brownian.BC.SpatialTransfer
