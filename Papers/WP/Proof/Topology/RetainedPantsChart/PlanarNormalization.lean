import Papers.WP.Proof.Topology.PlanarJordan
import Papers.WP.Proof.Topology.PlanarMarkedPointMotion
import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.RetainedStandardPants

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open Set Metric Function Topology

namespace WP.Topology.RetainedPantsChart
open WP.External.PantsCluster

private theorem unitExterior_preconnected : IsPreconnected ((closedBall (0 : ℂ) 1)ᶜ) := by
  let S : Set ℂ := sphere 0 1
  let T : Set ℝ := Ioi 1
  let g (p : ℂ × ℝ) : ℂ := p.2 • p.1
  have hS : IsPreconnected S := by
    apply isPreconnected_sphere
    have he : Module.rank ℝ ℂ = 2 := by
      rw [Complex.equivRealProdCLM.toLinearEquiv.rank_eq, rank_prod', Module.rank_self]
      norm_num
    rw [he]
    norm_num
  have hT : IsPreconnected T := isPreconnected_Ioi
  have hg : Continuous g := continuous_snd.smul continuous_fst
  have hEq : g '' (S ×ˢ T) = (closedBall (0 : ℂ) 1)ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨w,r⟩,⟨hw,hr⟩,rfl⟩
      change ¬ r • w ∈ closedBall (0 : ℂ) 1
      rw [mem_closedBall_zero_iff]
      have hw' := mem_sphere_zero_iff_norm.mp hw
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr), hw', mul_one]
      exact hr.not_ge
    · intro hz
      have hr : 1 < ‖z‖ := lt_of_not_ge (fun h => hz (mem_closedBall_zero_iff.mpr h))
      have hNZ : ‖z‖ ≠ 0 := (zero_lt_one.trans hr).ne'
      let w := ‖z‖⁻¹ • z
      have hw : w ∈ S := by
        apply mem_sphere_zero_iff_norm.mpr
        change ‖‖z‖⁻¹ • z‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hNZ]
      refine ⟨⟨w,‖z‖⟩,⟨hw,hr⟩,?_⟩
      change ‖z‖ • (‖z‖⁻¹ • z) = z
      rw [← mul_smul, mul_inv_cancel₀ hNZ,one_smul]
  rw [← hEq]
  exact (hS.prod hT).image g hg.continuousOn

private theorem compact_eq_unit_closedBall (K : Set ℂ) (hK : IsCompact K)
    (hInt : (interior K).Nonempty) (hFront : frontier K = sphere 0 1) : K = closedBall 0 1 := by
  have hClosed := hK.isClosed
  have hApart : Disjoint (interior K) Kᶜ := disjoint_left.mpr (fun _ h h' => h' (interior_subset h))
  have split {S : Set ℂ} (hS : S ⊆ (sphere (0 : ℂ) 1)ᶜ) : S ⊆ interior K ∪ Kᶜ := by
    intro z hz
    by_cases hzK : z ∈ K
    · left
      by_contra hzI
      apply hS hz
      rw [← hFront, frontier, hClosed.closure_eq]
      exact ⟨hzK,hzI⟩
    · exact Or.inr hzK
  have hExt : (closedBall (0 : ℂ) 1)ᶜ ⊆ Kᶜ := by
    rcases IsPreconnected.subset_or_subset isOpen_interior hClosed.isOpen_compl hApart
        (split (compl_subset_compl.mpr sphere_subset_closedBall)) unitExterior_preconnected with h | h
    · obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      let z : ℂ := (max R 1 + 1 : ℝ)
      have hr₀ : 0 < max R 1 + 1 := by linarith [le_max_right R 1]
      have hzNorm : ‖z‖ = max R 1 + 1 := by
        change ‖((max R 1 + 1 : ℝ) : ℂ)‖ = max R 1 + 1
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀]
      have hOut : z ∈ (closedBall (0 : ℂ) 1)ᶜ := by
        change ¬ z ∈ closedBall 0 1
        rw [mem_closedBall_zero_iff,hzNorm]
        linarith [le_max_right R 1]
      have hzR := mem_closedBall_zero_iff.mp (hR (interior_subset (h hOut)))
      rw [hzNorm] at hzR
      linarith [le_max_left R 1]
    · exact h
  have hBound : K ⊆ closedBall (0 : ℂ) 1 := compl_subset_compl.mp hExt
  have hBall : ball (0 : ℂ) 1 ⊆ interior K := by
    have hdis : ball (0 : ℂ) 1 ⊆ (sphere (0 : ℂ) 1)ᶜ := by
      intro z hz he
      exact (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp he)
    rcases IsPreconnected.subset_or_subset isOpen_interior hClosed.isOpen_compl hApart
        (split hdis) (convex_ball _ _).isPreconnected with h | h
    · exact h
    · obtain ⟨z,hz⟩ := hInt
      have hzF : z ∉ sphere (0 : ℂ) 1 := by
        rw [← hFront,frontier]
        exact fun h' => h'.2 hz
      have hzNorm : ‖z‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp (hBound (interior_subset hz)))
        (fun he => hzF (mem_sphere_zero_iff_norm.mpr he))
      exact (h (mem_ball_zero_iff.mpr hzNorm) (interior_subset hz)).elim
  refine Subset.antisymm hBound ?_
  intro z hz
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with h | h
  · exact interior_subset (hBall (mem_ball_zero_iff.mpr h))
  · have hzF : z ∈ frontier K := hFront ▸ mem_sphere_zero_iff_norm.mpr h
    exact hClosed.closure_eq ▸ frontier_subset_closure hzF

abbrev ClosedPantsDisk := closedBall (0 : ℂ) 1

/-- Straighten a compact planar region using its actual frontier parametrization. -/
theorem exists_planar_frontier_disk_chart (K : Set ℂ) (hK : IsCompact K)
    (hInt : (interior K).Nonempty) (f : C(sphere (0 : ℂ) 1,ℂ)) (hf : Injective f)
    (hRange : range f = frontier K) :
    ∃ e : K ≃ₜ ClosedPantsDisk, ∀ x : K, x.val ∈ frontier K ↔ ‖(e x).val‖ = 1 := by
  obtain ⟨E,hE⟩ := WP.Topology.PlanarJordan.extend_circle f hf
  have hSphere : E '' sphere (0 : ℂ) 1 = frontier K := by
    rw [← hRange]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,(hE ⟨x,hx⟩).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,hE x⟩
  let D := E.symm '' K
  have hD : IsCompact D := hK.image E.symm.continuous
  have hDf : frontier D = sphere (0 : ℂ) 1 := by
    change frontier ((E.symm : ℂ → ℂ) '' K) = _
    rw [← E.symm.image_frontier, ← hSphere, image_image]
    simp
  have hDi : (interior D).Nonempty := by
    change (interior ((E.symm : ℂ → ℂ) '' K)).Nonempty
    rw [← E.symm.image_interior]
    exact hInt.image _
  have hDisk : D = ClosedPantsDisk := compact_eq_unit_closedBall D hD hDi hDf
  let e := (E.symm.image K).trans (Homeomorph.setCongr hDisk)
  refine ⟨e,fun x => ?_⟩
  change x.val ∈ frontier K ↔ ‖E.symm x.val‖ = 1
  rw [← hSphere, ← mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨w,hw,he⟩
    have hx : E.symm x.val = w := by rw [← he,Homeomorph.symm_apply_apply]
    exact hx.symm ▸ hw
  · intro he
    exact ⟨E.symm x.val, he, E.apply_symm_apply x.val⟩

abbrev DiskWithMarksRemoved (a b : ℂ) := {z : ℂ // ‖z‖ ≤ 1 ∧ z ≠ a ∧ z ≠ b}

/-- Put the two actual distinct interior marks at the two frozen coordinates. -/
theorem exists_puncture_normalization (a b : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hab : a ≠ b) :
    ∃ e : DiskWithMarksRemoved a b ≃ₜ TwicePuncturedDisk,
      ∀ z, ‖z.val‖ = 1 ↔ ‖(e z).val‖ = 1 := by
  let u : Fin 2 → ℂ := ![a,b]
  let v : Fin 2 → ℂ := ![(1/2 : ℂ),-(1/2 : ℂ)]
  have hu : Injective u := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hab (by simpa [u] using h)).elim
    · exact (hab (by simpa [u] using h.symm)).elim
    · rfl
  have hhalf : ((1/2 : ℂ)) ≠ -(1/2 : ℂ) := by
    intro h
    have he := congrArg Complex.re h
    norm_num at he
  have hv : Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hhalf (by simpa [v] using h)).elim
    · exact (hhalf (by simpa [v] using h.symm)).elim
    · rfl
  have huB (i : Fin 2) : u i ∈ ball (0 : ℂ) 1 \ (∅ : Set ℂ) := by
    refine ⟨mem_ball_zero_iff.mpr ?_,by simp⟩
    fin_cases i
    · simpa [u] using ha
    · simpa [u] using hb
  have hnorm : ‖(1/2 : ℂ)‖ < 1 := by
    have he : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
    rw [he,Complex.norm_real]
    norm_num
  have hvB (i : Fin 2) : v i ∈ ball (0 : ℂ) 1 \ (∅ : Set ℂ) := by
    refine ⟨mem_ball_zero_iff.mpr ?_,by simp⟩
    fin_cases i <;> simpa [v] using hnorm
  obtain ⟨F,K,_,hK,hFix,hF⟩ := WP.Topology.PlanarMarkedPointMotion.exists_unit_disk_homeomorph_matching_marks
    (∅ : Set ℂ) finite_empty u v hu hv huB hvB
  have h₀ : F a = (1/2 : ℂ) := hF 0
  have h₁ : F b = -(1/2 : ℂ) := hF 1
  have hFix' (z : ℂ) (hz : 1 ≤ ‖z‖) : F z = z := by
    apply hFix
    intro hzK
    exact (not_lt_of_ge hz) (mem_ball_zero_iff.mp ((hK hzK).1))
  have hOutside (z : ℂ) : 1 ≤ ‖F z‖ ↔ 1 ≤ ‖z‖ := by
    constructor
    · intro h
      exact (F.injective (hFix' _ h)) ▸ h
    · intro h
      simpa only [hFix' _ h] using h
  have hBoundary (z : ℂ) : ‖F z‖ = 1 ↔ ‖z‖ = 1 := by
    constructor
    · intro h
      have hz := (hOutside z).mp h.ge
      rwa [hFix' _ hz] at h
    · intro h
      rwa [hFix' _ h.ge]
  have hLe (z : ℂ) : ‖z‖ ≤ 1 ↔ ‖F z‖ ≤ 1 := by
    constructor
    · intro h
      rcases lt_or_eq_of_le h with h | h
      · exact (lt_of_not_ge (fun h' => h.not_ge ((hOutside z).mp h'))).le
      · exact ((hBoundary z).mpr h).le
    · intro h
      rcases lt_or_eq_of_le h with h | h
      · exact (lt_of_not_ge (fun h' => h.not_ge ((hOutside z).mpr h'))).le
      · exact ((hBoundary z).mp h).le
  let e : DiskWithMarksRemoved a b ≃ₜ TwicePuncturedDisk := F.subtype (fun z => by
    have ht₀ : z = a ↔ F z = (1/2 : ℂ) := by rw [← h₀,F.injective.eq_iff]
    have ht₁ : z = b ↔ F z = -(1/2 : ℂ) := by rw [← h₁,F.injective.eq_iff]
    exact and_congr (hLe z) (and_congr (not_congr ht₀) (not_congr ht₁)))
  refine ⟨e,fun z => ?_⟩
  exact (hBoundary z.val).symm

end WP.Topology.RetainedPantsChart
