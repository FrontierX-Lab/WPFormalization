import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.CoordinateGerms

noncomputable section
open Set Complex Topology Filter IsManifold
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff

namespace WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Actual old-chart transitions are the transitions of the ORIGINAL analytic quotient. -/
theorem old_old_transition (p q : OrbitSurface Γ) :
    ContDiffOn ℂ ω ((oldFilledChart Γ p).symm.trans (oldFilledChart Γ q))
      ((oldFilledChart Γ p).symm.trans (oldFilledChart Γ q)).source := by
  intro z hz
  change z ∈ (oldFilledChart Γ p).target ∧
    (oldFilledChart Γ p).symm z ∈ (oldFilledChart Γ q).source at hz
  have hp : z ∈ (chartAt ℂ p).target := by
    simpa only [oldFilledChart_target] using hz.1
  have hq : (chartAt ℂ p).symm z ∈ (chartAt ℂ q).source := by
    apply (oldPoint_mem_oldChart_source Γ q _).mp
    simpa only [oldFilledChart_symm_apply] using hz.2
  have hf := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (chart_mem_maximalAtlas p) hp
  have hg := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (chart_mem_maximalAtlas q) hq
  have hh := (hg.comp z hf).contDiffAt
  have he : (fun v : ℂ => chartAt ℂ q ((chartAt ℂ p).symm v)) =
      (oldFilledChart Γ p).symm.trans (oldFilledChart Γ q) := by
    funext v
    simp only [OpenPartialHomeomorph.trans_apply, oldFilledChart_symm_apply,
      oldFilledChart_oldPoint]
  change ContDiffAt ℂ ω (fun v : ℂ => chartAt ℂ q ((chartAt ℂ p).symm v)) z at hh
  rw [he] at hh
  exact hh.contDiffWithinAt

/-- On an overlap with an old chart, the center coordinate is the actual
holomorphic q-coordinate, rather than an assumed transition field. -/
theorem old_center_transition (p : OrbitSurface Γ) (c : ParabolicCuspClass Γ) :
    ContDiffOn ℂ ω ((oldFilledChart Γ p).symm.trans (centerFilledChart Γ c))
      ((oldFilledChart Γ p).symm.trans (centerFilledChart Γ c)).source := by
  intro z hz
  change z ∈ (oldFilledChart Γ p).target ∧
    (oldFilledChart Γ p).symm z ∈ (centerFilledChart Γ c).source at hz
  have hp : z ∈ (chartAt ℂ p).target := by
    simpa only [oldFilledChart_target] using hz.1
  have hr : (chartAt ℂ p).symm z ∈ Set.range (classDiskMap Γ fillCut fillCut_pos c) := by
    apply (oldPoint_mem_center_source_iff Γ c _).mp
    simpa only [oldFilledChart_symm_apply] using hz.2
  obtain ⟨w, hw⟩ := hr
  have hf := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (chart_mem_maximalAtlas p) hp
  have hg := center_coordinate_analytic Γ c w
  have hh := (hg.comp_of_eq hf hw.symm).contDiffAt
  have he : ((fun x : OrbitSurface Γ => centerFilledChart Γ c (oldPoint Γ x)) ∘
      (chartAt ℂ p).symm) =
      (oldFilledChart Γ p).symm.trans (centerFilledChart Γ c) := by
    funext v
    rfl
  rw [he] at hh
  exact hh.contDiffWithinAt

/-- The inverse q-coordinate is holomorphic on every actual old-chart overlap. -/
theorem center_old_transition (c : ParabolicCuspClass Γ) (p : OrbitSurface Γ) :
    ContDiffOn ℂ ω ((centerFilledChart Γ c).symm.trans (oldFilledChart Γ p))
      ((centerFilledChart Γ c).symm.trans (oldFilledChart Γ p)).source := by
  intro z hz
  change z ∈ (centerFilledChart Γ c).target ∧
    (centerFilledChart Γ c).symm z ∈ (oldFilledChart Γ p).source at hz
  have hn : ‖z‖ < fillRadius := by
    simpa only [centerFilledChart_target, Set.mem_ofPred_eq] using hz.1
  have hx : (centerFilledChart Γ c).symm z ∈ Set.range (oldPoint Γ) := by
    have h : (centerFilledChart Γ c).symm z ∈ (oldInclusionPartial Γ).target := hz.2.1
    simpa only [oldInclusionPartial_target] using h
  obtain ⟨x, hx⟩ := hx
  have hs : oldPoint Γ x ∈ (centerFilledChart Γ c).source :=
    hx ▸ (centerFilledChart Γ c).map_target hz.1
  obtain ⟨w, hw⟩ := (oldPoint_mem_center_source_iff Γ c x).mp hs
  have hzw : z = w.val := by
    calc z = centerFilledChart Γ c (oldPoint Γ x) :=
          ((centerFilledChart Γ c).right_inv hz.1).symm.trans (congrArg _ hx.symm)
         _ = w.val := by rw [← hw, centerFilledChart_oldF]
  have hf := center_inverse_to_old_analytic Γ c w
  rw [← hzw] at hf
  have hp : (oldInclusionPartial Γ).symm ((centerFilledChart Γ c).symm z) ∈
      (chartAt ℂ p).source := hz.2.2
  have hg := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (chart_mem_maximalAtlas p) hp
  exact ((hg.comp z hf).contDiffAt).contDiffWithinAt

/-- Distinct original cusp disks have disjoint images. Same-disk transitions
are the literal identity, including the added center. -/
theorem center_center_transition (c d : ParabolicCuspClass Γ) :
    ContDiffOn ℂ ω ((centerFilledChart Γ c).symm.trans (centerFilledChart Γ d))
      ((centerFilledChart Γ c).symm.trans (centerFilledChart Γ d)).source := by
  intro z hz
  change z ∈ (centerFilledChart Γ c).target ∧
    (centerFilledChart Γ c).symm z ∈ (centerFilledChart Γ d).source at hz
  have hc := (centerFilledChart Γ c).map_target hz.1
  rw [centerFilledChart_source] at hc
  have hd := hz.2
  rw [centerFilledChart_source] at hd
  have hcd : c = d := by
    by_contra hne
    exact Set.disjoint_left.mp (centerChart_ranges_disjoint Γ c d hne) hc hd
  subst d
  have he : ((centerFilledChart Γ c).symm.trans (centerFilledChart Γ c)) =ᶠ[𝓝 z] id := by
    filter_upwards [(centerFilledChart Γ c).open_target.mem_nhds hz.1] with v hv
    exact (centerFilledChart Γ c).right_inv hv
  exact (contDiffAt_id.congr_of_eventuallyEq he).contDiffWithinAt

theorem filled_transition (e e' : OpenPartialHomeomorph (FilledPoint Γ) ℂ)
    (he : e ∈ atlas ℂ (FilledPoint Γ)) (he' : e' ∈ atlas ℂ (FilledPoint Γ)) :
    ContDiffOn ℂ ω (e.symm.trans e') (e.symm.trans e').source := by
  change e ∈ Set.range (oldFilledChart Γ) ∪ Set.range (centerFilledChart Γ) at he
  change e' ∈ Set.range (oldFilledChart Γ) ∪ Set.range (centerFilledChart Γ) at he'
  rcases he with ⟨p, rfl⟩ | ⟨c, rfl⟩ <;> rcases he' with ⟨q, rfl⟩ | ⟨d, rfl⟩
  · exact old_old_transition Γ p q
  · exact old_center_transition Γ p d
  · exact center_old_transition Γ c q
  · exact center_center_transition Γ c d

/-- The original final filling topology carries a genuine analytic Riemann
surface structure, obtained from actual old quotient and cusp q-charts. -/
instance filledAnalyticManifold : IsManifold 𝓘(ℂ) ω (FilledPoint Γ) := by
  apply isManifold_of_contDiffOn 𝓘(ℂ) ω (FilledPoint Γ)
  intro e e' he he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, Set.range_id, inter_univ]
  exact filled_transition Γ e e' he he'

/-- The original complex structure on Q is retained by its actual inclusion. -/
theorem oldPoint_analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (oldPoint Γ) := by
  intro p
  apply (contMDiffAt_iff_target_of_mem_source
    (y := oldPoint Γ p) (oldFilledChart_mem_source Γ p)).mpr
  refine ⟨(continuous_oldPoint Γ).continuousAt, ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.id_comp]
  change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
    (fun y : OrbitSurface Γ => oldFilledChart Γ p (oldPoint Γ y)) p
  exact old_coordinate_analytic Γ p p (mem_chart_source ℂ p)

end WP.V5.Local.ConformalWitness.FilledComplex
