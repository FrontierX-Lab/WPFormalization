import Papers.WP.Proof.External.PantsFamilyUniqueness

noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Stage1.NativePantsEnds
open Set WP.External.PantsCluster WP.External.HyperbolicPacking

/-- The WHOLE standard pants model, with its outer physical boundary
retained, is noncompact. This is not a statement about its open interior. -/
theorem twicePuncturedDisk_not_isCompact_univ :
    ¬IsCompact (univ : Set TwicePuncturedDisk) := by
  intro hcompact
  let a : ℂ := 1/2
  let S : Set ℂ := {z | ‖z‖≤1 ∧ z≠a ∧ z≠-a}
  have hImage : (Subtype.val : TwicePuncturedDisk → ℂ) '' univ=S := by
    ext z
    constructor
    · rintro ⟨p,_,rfl⟩
      exact p.property
    · intro hz
      exact ⟨⟨z,hz⟩,mem_univ _,rfl⟩
  have hClosed : IsClosed S := by
    rw [←hImage]
    exact (hcompact.image continuous_subtype_val).isClosed
  have ha : a∈closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let r := min (ε/2) (1/4)
    have hr : 0<r := lt_min (half_pos hε) (by norm_num)
    have hr₁ : r≤1/4 := min_le_right _ _
    have hrε : r<ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    refine ⟨a+(r:ℂ),?_,?_⟩
    · refine ⟨?_,?_,?_⟩
      · calc
          ‖a+(r:ℂ)‖≤‖a‖+‖(r:ℂ)‖ := norm_add_le _ _
          _≤1 := by
            rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
            norm_num [a]
            linarith
      · intro he
        have h := congrArg Complex.re he
        simp only [Complex.add_re,Complex.ofReal_re] at h
        linarith
      · intro he
        have h := congrArg Complex.re he
        simp only [Complex.add_re,Complex.ofReal_re,Complex.neg_re] at h
        norm_num [a] at h
        linarith
    · rw [dist_eq_norm]
      have he : a-(a+(r:ℂ))= -(r:ℂ) := by abel
      rw [he,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact hrε
  rw [hClosed.closure_eq] at ha
  exact ha.2.1 rfl

/-- Noncompactness transfers through the WHOLE boundary-aware model chart. -/
theorem hasPantsTopology_not_isCompact_univ (B : BorderedGeometry.{u,v})
    (hp : HasPantsTopology B) : ¬IsCompact (univ : Set B.surface.Point) := by
  obtain ⟨e,_⟩ := hp
  intro hc
  apply twicePuncturedDisk_not_isCompact_univ
  simpa only [Set.image_univ,e.surjective.range_eq] using hc.image e.continuous

end WP.V5.Stage1.NativePantsEnds
