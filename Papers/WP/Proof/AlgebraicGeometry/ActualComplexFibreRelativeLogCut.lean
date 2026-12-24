import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeCutoff

/-! Keep at least one local logarithm unchanged on a compact set. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.FibreIntegral.Relative

variable {X : Type} [TopologicalSpace X]

theorem bounded_choice {K : Set X} (hk : IsCompact K) {A B : X → Prop} {f g : X → ℝ}
    (h : ∀ p ∈ K, (A p ∧ ContinuousAt f p) ∨ (B p ∧ ContinuousAt g p))
    (ha : ∀ p, A p → ∀ᶠ y in 𝓝 p, A y) (hb : ∀ p, B p → ∀ᶠ y in 𝓝 p, B y) :
    ∃ r : ℝ, ∀ p ∈ K, (A p ∧ ‖f p‖ < r) ∨ (B p ∧ ‖g p‖ < r) := by
  let U (r : ℝ) := {p | (A p ∧ ‖f p‖ < r) ∨ (B p ∧ ‖g p‖ < r)}
  have hm : Monotone U := by
    intro r s hrs p hp
    exact hp.imp (fun h' => ⟨h'.1,h'.2.trans_le hrs⟩) (fun h' => ⟨h'.1,h'.2.trans_le hrs⟩)
  have hcov : K ⊆ ⋃ r, interior (U r) := by
    intro p hp
    rcases h p hp with ⟨ha',hc⟩|⟨hb',hc⟩
    · obtain ⟨r,hr⟩ := exists_gt ‖f p‖
      refine mem_iUnion.mpr ⟨r,mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [ha p ha',hc.norm.eventually (gt_mem_nhds hr)] with y hy h'
      exact Or.inl ⟨hy,h'⟩
    · obtain ⟨r,hr⟩ := exists_gt ‖g p‖
      refine mem_iUnion.mpr ⟨r,mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [hb p hb',hc.norm.eventually (gt_mem_nhds hr)] with y hy h'
      exact Or.inr ⟨hy,h'⟩
  obtain ⟨r,hr⟩ := hk.elim_directed_cover _ (fun _ => isOpen_interior) hcov
    (fun r s => ⟨max r s,interior_mono (hm (le_max_left _ _)),
      interior_mono (hm (le_max_right _ _))⟩)
  have hU : K ⊆ U r := hr.trans interior_subset
  exact ⟨r,fun _ hp => hU hp⟩

theorem scalar_cutoff (r : ℝ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ 0 = 0 ∧
      ∀ t : ℝ, ‖t‖ < r → φ =ᶠ[𝓝 t] id := by
  obtain ⟨f,hf,hc,_,he⟩ := compact_cutoff (isCompact_closedBall (0 : ℝ) r)
    isOpen_univ (subset_univ _)
  refine ⟨f * id,hf.mul contDiff_id,hc.mul_right,by simp,?_⟩
  intro t ht
  filter_upwards [he t (mem_closedBall_zero_iff.mpr ht.le)] with y hy
  rw [Pi.mul_apply,show f y = 1 from hy,one_mul]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.FibreIntegral.Relative
