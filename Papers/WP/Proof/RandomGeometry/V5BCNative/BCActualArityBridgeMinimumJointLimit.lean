import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeCircularMinimumSelector
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Weak convergence with a random cyclic root whose original minimum gap vanishes. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)
private abbrev Circle := AddCircle (1 : ℝ)
private abbrev RootedPath := ArityPath × Circle

def actualArityBridgeAttachMinimum (x : ArityPath) : RootedPath :=
  (x, actualArityBridgeCircularMinimum x)

theorem measurable_actualArityBridgeAttachMinimum : Measurable actualArityBridgeAttachMinimum :=
  measurable_id.prodMk measurable_actualArityBridgeCircularMinimum

private theorem rooted_tight_of_marginal {ν : ℕ → ProbabilityMeasure RootedPath}
    (h : IsTightMeasureSet (range fun n => ((ν n).map Prod.fst : Measure ArityPath))) :
    IsTightMeasureSet (range fun n => (ν n : Measure RootedPath)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h ⊢
  intro ε hε
  obtain ⟨K, hK, hMass⟩ := h ε hε
  refine ⟨K ×ˢ univ, hK.prod isCompact_univ, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hn := hMass _ (mem_range_self n)
  change (Measure.map Prod.fst (ν n : Measure RootedPath)) Kᶜ ≤ ε at hn
  rw [Measure.map_apply continuous_fst.measurable hK.isClosed.measurableSet.compl] at hn
  have hSet : (K ×ˢ (univ : Set Circle))ᶜ = Prod.fst ⁻¹' Kᶜ := by ext; simp
  simpa only [hSet] using hn

private theorem limit_gap_zero {ι : Type*} {F : Filter ι} [F.NeBot]
    {ν : ι → ProbabilityMeasure RootedPath} {ν₀ : ProbabilityMeasure RootedPath}
    (hLim : Tendsto ν F (𝓝 ν₀))
    (hh : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F,
      ∀ᵐ p ∂(ν i : Measure RootedPath), actualArityBridgeCircularGap p ≤ ε) :
    ∀ᵐ p ∂(ν₀ : Measure RootedPath), actualArityBridgeCircularGap p = 0 := by
  have hε (n : ℕ) :
      ∀ᵐ p ∂(ν₀ : Measure RootedPath), actualArityBridgeCircularGap p ≤ ((n : ℝ) + 1)⁻¹ := by
    let δ := ((n : ℝ) + 1)⁻¹
    have hp : 0 < δ := by dsimp [δ]; positivity
    let E := {p : RootedPath | δ < actualArityBridgeCircularGap p}
    have hOpen : IsOpen E := isOpen_lt continuous_const continuous_actualArityBridgeCircularGap
    have hEv : (fun i => (ν i : Measure RootedPath) E) =ᶠ[F] fun _ => 0 := by
      filter_upwards [hh δ hp] with i hi
      have hNull := ae_iff.1 hi
      simpa only [E, not_le] using hNull
    have hP := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hLim hOpen
    rw [liminf_congr hEv, liminf_const] at hP
    exact ae_iff.2 (by simpa only [E, not_le] using le_antisymm hP bot_le)
  filter_upwards [ae_all_iff.2 hε] with p hp
  apply le_antisymm _ (actualArityBridgeCircularGap_nonneg p.1 p.2)
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
  exact (not_lt_of_ge (hp n)) (by simpa only [one_div] using hn)

private theorem law_eq_attached_minimum (ν : ProbabilityMeasure RootedPath)
    (μ : ProbabilityMeasure ArityPath) (hFirst : ν.map Prod.fst = μ)
    (hUnique : ∀ᵐ x ∂(μ : Measure ArityPath), actualArityBridgeUniqueArgmin x)
    (hGap : ∀ᵐ p ∂(ν : Measure RootedPath), actualArityBridgeCircularGap p = 0) :
    ν = μ.map actualArityBridgeAttachMinimum := by
  have hMarginal : (ν : Measure RootedPath).map Prod.fst = (μ : Measure ArityPath) :=
    congrArg (fun π : ProbabilityMeasure ArityPath => (π : Measure ArityPath)) hFirst
  have hGood : ∀ᵐ p ∂(ν : Measure RootedPath), actualArityBridgeUniqueArgmin p.1 :=
    (ae_map_iff continuous_fst.measurable.aemeasurable
      measurableSet_actualArityBridgeUniqueArgmin).1 (hMarginal.symm ▸ hUnique)
  have he : (id : RootedPath → RootedPath) =ᵐ[(ν : Measure RootedPath)]
      actualArityBridgeAttachMinimum ∘ Prod.fst := by
    filter_upwards [hGood, hGap] with p hp hZ
    have hm := (actualArityBridgeCircularGap_eq_zero_iff p.1
      (actualArityBridgeCircularMinimum p.1)).2
        (actualArityBridgeCircularMinimum_minimizes _)
    exact Prod.ext rfl (hp p.2 _ hZ hm)
  apply Subtype.ext
  change (ν : Measure RootedPath) = (μ : Measure ArityPath).map actualArityBridgeAttachMinimum
  rw [← hMarginal,
    Measure.map_map measurable_actualArityBridgeAttachMinimum continuous_fst.measurable,
    ← Measure.map_congr he, Measure.map_id]

/-- A sequence of actual rooted paths converges jointly when its arity paths converge to the
genuine centered bridge and its cyclic roots become approximate minima. -/
theorem actualArityBridgeMinimum_joint_weak_limit {ν : ℕ → ProbabilityMeasure RootedPath}
    (hMarginal : Tendsto (fun n => (ν n).map Prod.fst) atTop
      (𝓝 (actualMarkedBridgeWienerLaw 0)))
    (hTight : IsTightMeasureSet (range fun n => ((ν n).map Prod.fst : Measure ArityPath)))
    (hNear : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ᵐ p ∂(ν n : Measure RootedPath), actualArityBridgeCircularGap p ≤ ε) :
    Tendsto ν atTop (𝓝 ((actualMarkedBridgeWienerLaw 0).map actualArityBridgeAttachMinimum)) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have hCompact : IsCompact (closure (range ν)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply (rooted_tight_of_marginal hTight).subset
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact mem_range_self n
  obtain ⟨ν₀, _, hLim : Tendsto ν U (𝓝 ν₀)⟩ :=
    hCompact.ultrafilter_le_nhds (U.map ν)
      ((by simp : (U.map ν : Filter (ProbabilityMeasure RootedPath)) ≤ 𝓟 (range ν)).trans
        (monotone_principal subset_closure))
  have hFirst := tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hLim continuous_fst)
    (hMarginal.comp hU)
  have hZero := limit_gap_zero hLim (fun ε hε => (hNear ε hε).filter_mono hU)
  rw [law_eq_attached_minimum ν₀ _ hFirst actualMarkedBridgeWienerLaw_ae_uniqueArgmin hZero] at hLim
  exact hLim

/-- The original rooted interpolation converges after continuous circular rotation. -/
theorem actualArityBridgeMinimum_rotated_weak_limit {ν : ℕ → ProbabilityMeasure RootedPath}
    (hMarginal : Tendsto (fun n => (ν n).map Prod.fst) atTop
      (𝓝 (actualMarkedBridgeWienerLaw 0)))
    (hTight : IsTightMeasureSet (range fun n => ((ν n).map Prod.fst : Measure ArityPath)))
    (hNear : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ᵐ p ∂(ν n : Measure RootedPath), actualArityBridgeCircularGap p ≤ ε) :
    Tendsto (fun n => (ν n).map (Function.uncurry actualArityBridgeCircularRotation)) atTop
      (𝓝 (((actualMarkedBridgeWienerLaw 0).map actualArityBridgeAttachMinimum).map
        (Function.uncurry actualArityBridgeCircularRotation))) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (actualArityBridgeMinimum_joint_weak_limit hMarginal hTight hNear)
    continuous_actualArityBridgeCircularRotation

end WP.V5.Brownian.BC.OrdinaryOffspring
