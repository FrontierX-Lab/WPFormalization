import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointCoupling
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointConvergence

/-! Repoint the limiting metric at an independent mass sample, without
making a choice of a measurable map between representatives of the two codes. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open SignedPlaneTree

private abbrev Triple := (C(I, ℝ) × C(I, ℝ)) × C(I × I, ℝ)
private abbrev Joint := Observation × Observation

def Correspondence (p q : Observation) (G : I → I → Prop) : Prop :=
  G 0 0 ∧ (∀ s, ∃ t, G s t) ∧ (∀ t, ∃ s, G s t) ∧
  (∀ s t s' t', G s t → G s' t' → p.1.2 (s, s') = q.1.2 (t, t')) ∧
  (∀ s t, G s t → p.1.1.2 s - p.1.1.2 0 = q.1.2 (t, q.2) - q.1.2 (0, q.2) ∧
    q.1.1.2 t - q.1.1.2 0 = p.1.2 (s, p.2) - p.1.2 (0, p.2))

private theorem correspondence_of_limit {p q : Observation} {m : ℕ → ℕ} {x y : ∀ n, Input (m n)}
    (hm : Tendsto m atTop atTop)
    (hp : Tendsto (fun n => observe (m n) (x n)) atTop (𝓝 p))
    (hq : Tendsto (fun n => observe (m n) (y n)) atTop (𝓝 q))
    (hp₀ : p.2 ≠ 0) (hq₀ : q.2 ≠ 0)
    (he : ∀ n, Exchanges (Nat.succ_pos (m n)) (x n) (y n)) :
    ∃ G, Correspondence p q G := by
  choose D hD using fun n => exists_compatible _ _ _ (he n)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  let f : Filter ℕ := l
  have hf : f ≤ atTop := Ultrafilter.of_le _
  have : f.NeBot := l.neBot
  let R (u v : ℕ → I) := ∀ n, D n (u n) (v n)
  let G (s t : I) := ∃ u v : ℕ → I, Tendsto u f (𝓝 s) ∧ Tendsto v f (𝓝 t) ∧ R u v
  have hc (w : ℕ → I) : ∃ r, Tendsto w f (𝓝 r) :=
    ⟨(l.map w).lim, (l.map w).le_nhds_lim⟩
  have hp' := hp.mono_left hf
  have hq' := hq.mono_left hf
  have hm' := hm.mono_left hf
  refine ⟨G, ⟨_, _, tendsto_const_nhds, tendsto_const_nhds, fun n => (hD n).1⟩,
    ?_, ?_, ?_, ?_⟩
  · intro s
    choose v hv using fun n => (hD n).2.1 s
    obtain ⟨t, ht⟩ := hc v
    exact ⟨t, _, v, tendsto_const_nhds, ht, hv⟩
  · intro t
    choose u hu using fun n => (hD n).2.2.1 t
    obtain ⟨s, hs⟩ := hc u
    exact ⟨s, u, _, hs, tendsto_const_nhds, hu⟩
  · rintro s t s' t' ⟨u, v, hu, hv, huv⟩ ⟨u', v', hu', hv', huv'⟩
    exact dist_limit hm' hp' hq' hu hv hu' hv'
      (fun n => (hD n).2.2.2.1 _ _ _ _ (huv n) (huv' n))
  · rintro s t ⟨u, v, hu, hv, huv⟩
    exact ⟨profile_limit hm' hq' hp' hv hu hq₀ (fun n => ((hD n).2.2.2.2 _ _ (huv n)).2),
      profile_limit hm' hp' hq' hu hv hp₀ (fun n => ((hD n).2.2.2.2 _ _ (huv n)).1)⟩

private theorem ae_nonzero (μ : ProbabilityMeasure Triple) :
    ∀ᵐ p ∂(μ.prod unitTimeLaw).toMeasure, p.2 ≠ 0 := by
  have h : MeasurePreserving Prod.snd (μ.prod unitTimeLaw).toMeasure (volume : Measure I) :=
    measurePreserving_snd
  refine h.quasiMeasurePreserving.ae (p := fun t : I => t ≠ 0) ?_
  rw [ae_iff]
  simp only [not_not]
  rw [show {a : I | a = 0} = {(0 : I)} from Set.ext fun _ => Iff.rfl, measure_singleton]

theorem exists_repointing {φ : ℕ → ℕ} {μ : ProbabilityMeasure Triple}
    (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∃ ν : ProbabilityMeasure Joint, ν.map Prod.fst = μ.prod unitTimeLaw ∧
      ν.map Prod.snd = μ.prod unitTimeLaw ∧
      ∀ᵐ w ∂ν.toMeasure, ∃ G, Correspondence w.1 w.2 G := by
  obtain ⟨ψ, ν, hψ, hν, ha, hb⟩ := exists_coupling hφ hμ
  have hf : MeasurePreserving Prod.fst ν.toMeasure (μ.prod unitTimeLaw).toMeasure :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure ha⟩
  have hs : MeasurePreserving Prod.snd ν.toMeasure (μ.prod unitTimeLaw).toMeasure :=
    ⟨measurable_snd, congrArg ProbabilityMeasure.toMeasure hb⟩
  refine ⟨ν, ha, hb, ?_⟩
  filter_upwards [ae_pairs hψ hν, hf.quasiMeasurePreserving.ae (ae_nonzero μ),
    hs.quasiMeasurePreserving.ae (ae_nonzero μ)] with w hw h₁ h₂
  obtain ⟨m, x, hm, hx⟩ := hw
  exact correspondence_of_limit (x := x)
    (y := fun n => exchangeEquiv (Nat.succ_pos (m n)) (x n))
    hm hx.fst_nhds hx.snd_nhds h₁ h₂ (fun n => exchanges_exchange _ _)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
