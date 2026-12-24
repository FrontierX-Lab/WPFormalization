import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceTopologicalEnds
import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.Hausdorff

/-! Match the three actual disjoint geometric cusp charts with the three
topological punctures of the original reference quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Metric Topology Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local.FN WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.FilledComplex

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

abbrev capHalfRadius : ℝ := fillRadius / 2

/-- One genuine small cusp region on the actual unfilled orbit quotient. -/
def originalSmallCusp (c : ParabolicCuspClass Γ) : Set (OrbitSurface Γ) :=
  classDiskMap Γ fillCut fillCut_pos c '' {w : PuncturedDisk fillRadius | ‖w.val‖ < capHalfRadius}

theorem originalSmallCusp_open (c : ParabolicCuspClass Γ) : IsOpen (originalSmallCusp Γ c) := by
  apply (classDiskMap_isOpenEmbedding Γ fillCut fillCut_pos fillCut_small c).isOpenMap
  exact isOpen_lt continuous_subtype_val.norm continuous_const

theorem originalSmallCusp_pairwise_disjoint :
    Pairwise (fun c d => Disjoint (originalSmallCusp Γ c) (originalSmallCusp Γ d)) := by
  intro c d h
  have hDis := classDiskMap_closed_ranges_disjoint Γ fillCut fillCut_pos (by norm_num) h
  refine hDis.mono ?_ ?_
  · rintro _ ⟨w,_,rfl⟩
    exact subset_closure (mem_range_self w)
  · rintro _ ⟨w,_,rfl⟩
    exact subset_closure (mem_range_self w)

theorem originalSmallCusp_frontier_compact (c : ParabolicCuspClass Γ) :
    IsCompact (frontier (originalSmallCusp Γ c)) := by
  have hR : 0 < fillRadius := cuspDiskRadius_pos fillCut
  have hcut : capHalfRadius < fillRadius := half_lt_self hR
  let f : sphere (0 : ℂ) capHalfRadius → PuncturedDisk fillRadius :=
    fun z => ⟨z.val,by
      have he := mem_sphere_zero_iff_norm.mp z.property
      exact ⟨norm_pos_iff.mp (by rw [he]; exact half_pos hR),by rw [he]; exact hcut⟩⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hC : IsCompact (range (classDiskMap Γ fillCut fillCut_pos c ∘ f)) :=
    isCompact_range ((classDiskMap Γ fillCut fillCut_pos c).continuous.comp hf)
  apply hC.of_isClosed_subset isClosed_frontier
  intro x hx
  have hClosed := isClosed_classRadialTail Γ c capHalfRadius hcut
  have hSub : originalSmallCusp Γ c ⊆ classRadialTail Γ c capHalfRadius := by
    rintro _ ⟨w,hw,rfl⟩
    change ‖w.val‖ < capHalfRadius at hw
    exact ⟨w,hw.le,rfl⟩
  obtain ⟨w,hw,he⟩ := closure_minimal hSub hClosed (frontier_subset_closure hx)
  have hNot : ¬ ‖w.val‖ < capHalfRadius := by
    intro h
    have hU : x ∈ originalSmallCusp Γ c := ⟨w,h,he⟩
    rw [frontier,(originalSmallCusp_open Γ c).interior_eq] at hx
    exact hx.2 hU
  exact ⟨⟨w.val,mem_sphere_zero_iff_norm.mpr (le_antisymm hw (le_of_not_gt hNot))⟩,he⟩

theorem originalSmallCusp_escapes_compact (c : ParabolicCuspClass Γ)
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) :
    ∃ x ∈ originalSmallCusp Γ c, x ∉ K := by
  have hR : 0 < fillRadius := cuspDiskRadius_pos fillCut
  let z₀ : FillDisk := ⟨0,by simpa using hR⟩
  let U := (centerChart Γ c) ⁻¹' (oldPoint Γ '' K)ᶜ
  have hU : IsOpen U := (hK.image (continuous_oldPoint Γ)).isClosed.isOpen_compl.preimage
    (continuous_centerChart Γ c)
  have hz₀ : z₀ ∈ U := by
    rintro ⟨y,_,he⟩
    have hf : centerChart Γ c z₀ = newPoint Γ c := by simp [z₀,centerChart]
    rw [hf] at he
    change Sum.inl y = Sum.inr c at he
    cases he
  obtain ⟨δ,hδ,hδU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let t : ℝ := min δ capHalfRadius / 2
  have ht : 0 < t := half_pos (lt_min hδ (half_pos hR))
  have hδt : t < δ := (half_lt_self (lt_min hδ (half_pos hR))).trans_le (min_le_left _ _)
  have hCut : t < capHalfRadius := (half_lt_self (lt_min hδ (half_pos hR))).trans_le (min_le_right _ _)
  have htR : t < fillRadius := hCut.trans (half_lt_self hR)
  let v : PuncturedDisk fillRadius :=
    ⟨(t : ℂ),by simp [ht.ne',Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,htR]⟩
  have hNorm : ‖v.val‖ < capHalfRadius := by
    change ‖(t : ℂ)‖ < _
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using hCut
  refine ⟨classDiskMap Γ fillCut fillCut_pos c v,⟨v,hNorm,rfl⟩,?_⟩
  have hBall : punctureInclusion v ∈ ball z₀ δ := by
    change dist (v.val : ℂ) 0 < δ
    rw [dist_zero_right]
    simpa only [v,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using hδt
  have hU' := hδU hBall
  change centerChart Γ c (punctureInclusion v) ∉ oldPoint Γ '' K at hU'
  rw [centerChart_puncture] at hU'
  exact fun hx => hU' (mem_image_of_mem _ hx)

/-- A genuine class disk labels every sufficiently deep model puncture on the same surface. -/
theorem three_actual_cusp_charts_match (e : OrbitSurface Γ ≃ₜ PantsInterior)
    (label : Fin 3 → ParabolicCuspClass Γ) (hLabel : Injective label) :
    ∃ (r : ℝ) (k : Fin 3 ≃ Fin 3), 0 < r ∧ r < 1/4 ∧
      ∀ i, referenceModelEnd r (k i) ⊆ e '' originalSmallCusp Γ (label i) := by
  let U (i : Fin 3) := e '' originalSmallCusp Γ (label i)
  apply referenceModelEnds_match_open_ends U
  · intro i
    exact e.isOpenMap _ (originalSmallCusp_open Γ (label i))
  · intro i j hij
    exact (originalSmallCusp_pairwise_disjoint Γ (hLabel.ne hij)).image (e.injective.injOn (s := Set.univ)) (subset_univ _) (subset_univ _)
  · intro i
    change IsCompact (frontier (e '' originalSmallCusp Γ (label i)))
    rw [← e.image_frontier]
    exact (originalSmallCusp_frontier_compact Γ (label i)).image e.continuous
  · intro i K hK
    obtain ⟨x,hx,hxK⟩ := originalSmallCusp_escapes_compact Γ (label i)
      (e.symm '' K) (hK.image e.symm.continuous)
    refine ⟨e x, mem_image_of_mem _ hx, fun he => hxK ⟨e x,he,e.symm_apply_apply x⟩⟩

#print axioms three_actual_cusp_charts_match

end WP.V5.Local.BorderedWP.TraceCoordinates
