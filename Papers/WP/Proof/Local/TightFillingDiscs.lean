import Papers.WP.Proof.Local.TightFillingMonodromy

/-! The open cusp discs cover the complement of the original surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut.TightFill
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.BorderedSource
open WP.External.ShortLoopStraighteningGeometry

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

open OpenPartialHomeomorph

theorem punctured (r : ℝ) (hr : 0 < r) : PathConnectedSpace (PuncturedDisk r) := by
  let e := univBall (0 : ℂ) r
  let A := ({0} : Set ℂ)ᶜ
  have ha : IsPathConnected A :=
    isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) _
  let _ := isPathConnected_iff_pathConnectedSpace.mp ha
  have he (z : A) : e z ≠ 0 ∧ ‖e z‖ < r := by
    have hz : z.val ∈ e.source := by simp [e]
    refine ⟨fun h => z.property (e.injOn hz (by simp [e]) ?_), ?_⟩
    · simpa only [e, univBall_apply_zero] using h
    · have hm := e.map_source hz
      simpa only [e, univBall_target _ hr, Metric.mem_ball, dist_zero_right] using hm
  let g : A → PuncturedDisk r := fun z => ⟨_, he z⟩
  have hg : Continuous g :=
    ((continuous_univBall (0 : ℂ) r).comp continuous_subtype_val).subtype_mk he
  refine (show Function.Surjective g from ?_).pathConnectedSpace hg
  intro z
  have hz : z.val ∈ e.target := by
    simpa only [e, univBall_target _ hr, Metric.mem_ball, dist_zero_right] using z.property.2
  refine ⟨⟨e.symm z.val, ?_⟩, Subtype.ext (e.right_inv hz)⟩
  intro h
  have ht : e.symm z.val = 0 := h
  exact z.property.1 ((e.right_inv hz).symm.trans (by rw [ht]; exact univBall_apply_zero _ _))

abbrev disc (c : ParabolicCuspClass Γ) := range (centerChart Γ c)

theorem connected_overlap (c : ParabolicCuspClass Γ) :
    IsPathConnected (range (oldInclusion Γ) ∩ disc Γ c) := by
  let _ := punctured _ (cuspDiskRadius_pos fillCut)
  have hc := (classDiskMap_isOpenEmbedding Γ fillCut fillCut_pos fillCut_small c).continuous
  have he : range (oldInclusion Γ) ∩ disc Γ c =
      range (oldPoint Γ ∘ classDiskMap Γ fillCut fillCut_pos c) := by
    rw [range_comp]
    change range (oldPoint Γ) ∩ range (centerChart Γ c) = _
    rw [inter_comm, ← image_preimage_eq_inter_range, ← image_univ (f := centerChart Γ c),
      oldPoint_preimage_center_image, preimage_univ, image_univ]
  rw [he]
  exact isPathConnected_range ((continuous_oldPoint Γ).comp hc)

theorem extend_filled [Finite (ParabolicCuspClass Γ)] {G : Type*} [Group G]
    (x : OrbitSurface Γ) (f : FundamentalGroup (OrbitSurface Γ) x →* G)
    (h : ∀ c, Kills (oldInclusion Γ) f (disc Γ c)) :
    ∃ F : FundamentalGroup (FilledPoint Γ) (oldPoint Γ x) →* G,
      ∀ a, F (FundamentalGroup.map (oldInclusion Γ) x a) = f a := by
  let _ : PathConnectedSpace ℍ := Axial.CyclicCoordinates.planeCoordinates.symm.pathConnectedSpace
  let _ : PathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.projection_surjective Γ).pathConnectedSpace (OrbitSurface.continuous_projection Γ)
  refine (extend (finite_univ (α := ParabolicCuspClass Γ)) (oldInclusion Γ)
    (oldPoint_isOpenEmbedding Γ) x f (disc Γ)
    (fun c _ => (centerChart_isOpenEmbedding Γ c).isOpen_range)
    (fun c _ => ?_) (fun c _ => connected_overlap Γ c) ?_ ?_ (fun c _ => h c)).2
  · let _ := filledCenterChart_contractible Γ c
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  · rintro a _ b _ hn (z | c) hz
    · exact ⟨z, rfl⟩
    exact (hn (((newPoint_mem_center_range Γ c a).mp hz.1).symm.trans
      ((newPoint_mem_center_range Γ c b).mp hz.2))).elim
  rintro (z | c)
  · exact Or.inl ⟨z, rfl⟩
  exact Or.inr ⟨c, mem_univ _, (newPoint_mem_center_range Γ c c).mpr rfl⟩

end WP.V5.GenuineChildCut.TightFill
