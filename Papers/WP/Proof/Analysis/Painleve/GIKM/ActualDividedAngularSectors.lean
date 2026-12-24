import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedContourPhysicalLocation
import Papers.WP.Proof.Analysis.Painleve.GIKM.PhysicalCircleCauchyArcParameter

/-! Original angular arcs adjacent to each matching-circle junction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open AddCircle Complex Filter Metric Set ActualAiry PainleveCauchyActual
open scoped Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private theorem airyCone_disjoint {j k : Fin 4} (h : j ≠ k) :
    Disjoint (airyCone j) (airyCone k) := by
  refine disjoint_left.mpr fun u hJ hK => h ?_
  fin_cases j <;> fin_cases k <;> first | rfl | exact (not_lt_of_gt hJ.1 hK.1).elim |
    exact (not_lt_of_gt hJ.2 hK.2).elim

private theorem exists_mapsTo_airyCone {f : ℝ → ℂ} (hf : Continuous f)
    {S : Set ℝ} (hS : IsConnected S) (hC : ∀ t ∈ S, ∃ k : Fin 4, f t ∈ airyCone k) :
    ∃ k : Fin 4, MapsTo f S (airyCone k) := by
  obtain ⟨t, ht⟩ := hS.nonempty
  obtain ⟨k, hk⟩ := hC t ht
  let U := f ⁻¹' airyCone k
  let V := ⋃ (j : Fin 4) (_ : j ≠ k), f ⁻¹' airyCone j
  have hU : IsOpen U := (airyCone_isOpen k).preimage hf
  have hV : IsOpen V :=
    isOpen_iUnion fun j => isOpen_iUnion fun _ => (airyCone_isOpen j).preimage hf
  have hDisj : Disjoint U V := by
    refine disjoint_left.mpr fun y hy hV' => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.mp hV'
    obtain ⟨hjk, hy'⟩ := mem_iUnion.mp hj
    exact disjoint_left.mp (airyCone_disjoint hjk) hy' hy
  have hIn : S ⊆ U ∪ V := by
    intro y hy
    obtain ⟨j, hj⟩ := hC y hy
    by_cases he : j = k
    · subst j
      exact Or.inl hj
    · exact Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨he, hj⟩⟩)
  exact ⟨k, hS.isPreconnected.subset_left_of_subset_union hU hV hDisj hIn ⟨t, ht, hk⟩⟩

/-- Each adjacent open angular interval stays in one actual Airy cone. -/
theorem exists_actualDividedAdjacentAngularSectors {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {p : ℂ}
    (hp : p ∈ sphere (-2 * (a : ℂ)) (a * ρ)) :
    ∃ q : ℝ, let φ := physicalCircleArc (-2 * (a : ℂ)) (a * ρ)
      φ (q : ℂ) = p ∧ ∃ j k : Fin 4, ∀ᶠ t : ℝ in 𝓝 q,
        (t < q → φ (t : ℂ) + 2 * (a : ℂ) ∈ airyCone j) ∧
        (q < t → φ (t : ℂ) + 2 * (a : ℂ) ∈ airyCone k) := by
  let c : ℂ := -2 * (a : ℂ)
  let R := a * ρ
  let φ := physicalCircleArc c R
  have hR := mul_pos h.positiveScale h.positiveRadius
  have hpR : ‖p - c‖ = R := by simpa only [mem_sphere, dist_eq_norm] using hp
  obtain ⟨θ, hθ⟩ := exists_circleCauchyPoint_norm c p
  rw [hpR] at hθ
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hq : φ (q : ℂ) = p := (physicalCircleArc_real c R q).trans hθ
  refine ⟨q, hq, ?_⟩
  let E := actualDividedJunctions a ρ \ {p}
  have hE : IsClosed E := ((finite_actualDividedJunctions a ρ).subset sdiff_subset).isClosed
  have hpE : p ∉ E := by simp [E]
  have hφ : Continuous (fun t : ℝ => φ (t : ℂ)) := by unfold φ physicalCircleArc; fun_prop
  have hNear : ∀ᶠ t : ℝ in 𝓝 q, φ (t : ℂ) ∈ Eᶜ :=
    hφ.continuousAt.preimage_mem_nhds (hE.isOpen_compl.mem_nhds (by rwa [hq]))
  obtain ⟨d, hd, hD⟩ := eventually_nhds_iff_ball.mp hNear
  let r := min (d / 2) (1 / 4)
  have hr : 0 < r := lt_min (half_pos hd) (by norm_num)
  have hrD : r < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hrC : r ≤ 1 / 4 := min_le_right _ _
  have hLt : q - r < q := by linarith
  have hRt : q < q + r := by linarith
  have hCone (t : ℝ) (ht : t ∈ Icc (q - r) (q + r)) (hne : t ≠ q) :
      ∃ k : Fin 4, φ (t : ℂ) + 2 * (a : ℂ) ∈ airyCone k := by
    have htD : t ∈ ball q d := mem_ball.mpr ((by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩ : dist t q ≤ r).trans_lt hrD)
    have hUnit : t ∈ Icc (q - 1 / 2) (q + 1 / 2) :=
      ⟨by linarith only [ht.1, hrC], by linarith only [ht.2, hrC]⟩
    have hP : φ (t : ℂ) ≠ p :=
      fun he => hne (physicalCircleArc_eq_center_in_unit_interval c hR.ne' hUnit (he.trans hq.symm))
    have hJ : φ (t : ℂ) ∉ actualDividedJunctions a ρ :=
      fun hj => hD t htD ⟨hj, fun he => hP (mem_singleton_iff.mp he)⟩
    have hS : φ (t : ℂ) ∈ sphere c R :=
      mem_sphere.mpr ((dist_eq_norm _ _).trans (norm_physicalCircleArc_real_shift c hR.le t))
    exact (actualDividedCircle_slit_and_cone_off_junction h hS hJ).2
  have hShift : Continuous (fun t : ℝ => φ (t : ℂ) + 2 * (a : ℂ)) := hφ.add continuous_const
  obtain ⟨j, hj⟩ := exists_mapsTo_airyCone hShift (isConnected_Ioo hLt) fun t ht =>
    hCone t ⟨ht.1.le, ht.2.le.trans hRt.le⟩ ht.2.ne
  obtain ⟨k, hk⟩ := exists_mapsTo_airyCone hShift (isConnected_Ioo hRt) fun t ht =>
    hCone t ⟨hLt.le.trans ht.1.le, ht.2.le⟩ ht.1.ne'
  refine ⟨j, k, ?_⟩
  filter_upwards [ball_mem_nhds q hr] with t ht
  have hAbs := abs_lt.mp (by simpa only [mem_ball, Real.dist_eq] using ht : |t - q| < r)
  exact ⟨fun h => hj ⟨by linarith only [hAbs.1], h⟩,
    fun h => hk ⟨h, by linarith only [hAbs.2]⟩⟩

end WP.Analysis.PainleveKapaevSaddleActual
