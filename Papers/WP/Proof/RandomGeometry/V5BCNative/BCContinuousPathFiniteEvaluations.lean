import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Tight path laws converge when all their finite evaluation laws converge.
The paired version uses both coordinates at the same evaluation times. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Brownian.BC

variable {T E F : Type*} [TopologicalSpace T] [MetricSpace E]

private theorem continuous_finite_pathEval (J : Finset T) :
    Continuous (fun f : C(T, E) => fun t : J => f t) := by
  exact continuous_pi fun t => continuous_eval_const (t : T)

variable [SecondCountableTopology T] [LocallyCompactSpace T]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- All finite evaluation laws determine a probability law on continuous paths. -/
theorem continuousPath_probabilityMeasure_ext {P Q : ProbabilityMeasure C(T, E)}
    (h : ∀ J : Finset T,
      P.map (fun f => fun t : J => f t) = Q.map (fun f => fun t : J => f t)) : P = Q := by
  let ev : C(T, E) → T → E := fun f t => f t
  have hm : Measurable ev := .of_eval fun t => ContinuousMap.measurable_eval t
  let family (J : Finset T) : Measure (J → E) :=
    (Q.map (fun f => fun t : J => f t) : Measure (J → E))
  let (J : Finset T) : IsFiniteMeasure (family J) := by
    dsimp [family]
    infer_instance
  have hRestrict (J : Finset T) : Measurable (J.restrict : (T → E) → J → E) :=
    .of_eval fun _ => measurable_pi_apply _
  have hQ : IsProjectiveLimit ((Q : Measure C(T, E)).map ev) family := by
    intro J
    rw [Measure.map_map (hRestrict J) hm]
    rfl
  have hP : IsProjectiveLimit ((P : Measure C(T, E)).map ev) family := by
    intro J
    rw [Measure.map_map (hRestrict J) hm]
    exact congrArg ProbabilityMeasure.toMeasure (h J)
  have hMap := hP.unique hQ
  have hSpace : MeasurableSpace.comap ev MeasurableSpace.pi =
      (inferInstance : MeasurableSpace C(T, E)) := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
      ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.comap_comp, Function.comp_def, ev]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro s hs
  have hs' : MeasurableSet[MeasurableSpace.comap ev MeasurableSpace.pi] s :=
    (congrArg (fun m => @MeasurableSet C(T, E) m s) hSpace).mpr hs
  obtain ⟨A, hA, hAS⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  calc
    (P : Measure C(T, E)) s = ((P : Measure C(T, E)).map ev) A := by
      rw [Measure.map_apply hm hA, hAS]
    _ = ((Q : Measure C(T, E)).map ev) A := congrArg (fun ν : Measure (T → E) => ν A) hMap
    _ = (Q : Measure C(T, E)) s := by rw [Measure.map_apply hm hA, hAS]

/-- Tightness and weak convergence at every finite set of times imply weak
convergence in the compact-open topology of the original continuous paths. -/
theorem tendsto_continuousPath_probabilityMeasure_of_finite_eval
    {P : ℕ → ProbabilityMeasure C(T, E)} {Q : ProbabilityMeasure C(T, E)}
    (hTight : IsTightMeasureSet (range fun n => (P n : Measure C(T, E))))
    (h : ∀ J : Finset T,
      Tendsto (fun n => (P n).map (fun f => fun t : J => f t)) atTop
        (𝓝 (Q.map (fun f => fun t : J => f t)))) : Tendsto P atTop (𝓝 Q) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have hc : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply hTight.subset
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact mem_range_self n
  obtain ⟨R, _, hR : Tendsto P U (𝓝 R)⟩ := hc.ultrafilter_le_nhds (U.map P)
    ((by simp : (U.map P : Filter (ProbabilityMeasure C(T, E))) ≤ 𝓟 (range P)).trans
      (monotone_principal subset_closure))
  have hRQ : R = Q := by
    apply continuousPath_probabilityMeasure_ext
    intro J
    exact tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hR
        (continuous_finite_pathEval J)) ((h J).comp hU)
  simpa only [hRQ] using hR

variable [MetricSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]

/-- Use the tightness of the two marginals and joint finite evaluation laws
to retain the coupling between the original pair of continuous paths. -/
theorem tendsto_pair_continuousPath_probabilityMeasure_of_joint_finite_eval
    {P : ℕ → ProbabilityMeasure (C(T, E) × C(T, F))}
    {Q : ProbabilityMeasure (C(T, E) × C(T, F))}
    (hE : IsTightMeasureSet (range fun n => ((P n).map Prod.fst : Measure C(T, E))))
    (hF : IsTightMeasureSet (range fun n => ((P n).map Prod.snd : Measure C(T, F))))
    (h : ∀ J : Finset T, Tendsto
      (fun n => (P n).map (fun f => fun t : J => (f.1 t, f.2 t))) atTop
      (𝓝 (Q.map (fun f => fun t : J => (f.1 t, f.2 t))))) : Tendsto P atTop (𝓝 Q) := by
  let join (f : C(T, E) × C(T, F)) : C(T, E × F) := f.1.prodMk f.2
  let split (f : C(T, E × F)) : C(T, E) × C(T, F) :=
    (ContinuousMap.fst.comp f, ContinuousMap.snd.comp f)
  have hj : Continuous join := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun v : (C(T, E) × C(T, F)) × T => (v.1.1 v.2, v.1.2 v.2))
    fun_prop
  have hs : Continuous split := by
    exact (ContinuousMap.continuous_postcomp _).prodMk (ContinuousMap.continuous_postcomp _)
  have hPair : IsTightMeasureSet (range fun n => (P n : Measure (C(T, E) × C(T, F)))) := by
    apply IsTightMeasureSet.prodMk
    · apply hE.subset
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact mem_range_self n
    · apply hF.subset
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact mem_range_self n
  have hJoined : IsTightMeasureSet (range fun n => ((P n).map join : Measure C(T, E × F))) := by
    apply (hPair.map hj).subset
    rintro _ ⟨n, rfl⟩
    exact mem_image_of_mem _ (mem_range_self n)
  have join_eval (R : ProbabilityMeasure (C(T, E) × C(T, F))) (J : Finset T) :
      (R.map join).map (fun f => fun t : J => f t) =
        R.map (fun f => fun t : J => (f.1 t, f.2 t)) := by
    apply Subtype.ext
    exact Measure.map_map (continuous_finite_pathEval J).measurable hj.measurable
  have hConv : Tendsto (fun n => (P n).map join) atTop (𝓝 (Q.map join)) := by
    apply tendsto_continuousPath_probabilityMeasure_of_finite_eval hJoined
    intro J
    simpa only [join_eval] using h J
  have split_join (R : ProbabilityMeasure (C(T, E) × C(T, F))) :
      (R.map join).map split = R := by
    apply Subtype.ext
    change Measure.map split (Measure.map join R.toMeasure) = R.toMeasure
    rw [Measure.map_map hs.measurable hj.measurable]
    have hId : split ∘ join = id := by
      funext p
      apply Prod.ext <;> ext t <;> rfl
    rw [hId, Measure.map_id]
  simpa only [split_join] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hConv hs

end WP.V5.Brownian.BC
