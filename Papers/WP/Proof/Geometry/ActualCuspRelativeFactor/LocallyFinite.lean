import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.ClassHeight
import Papers.WP.Proof.Geometry.ActualGlobalCollarFactor.LocallyFinite

/-! The original cap multiplier applied at every true cusp on the original
quotient of arbitrary area. It is smooth because each old point has a
neighborhood seeing at most one of the closed physical supports. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff BigOperators

namespace WP.V5.Spectral.CuspRelative
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original height ratio in the indicated actual primitive cusp. -/
def classCapFactor (c : ParabolicCuspClass Γ) (x : OrbitSurface Γ) : ℝ := by
  classical
  exact if hx : x ∈ cuspClassRegionAt Γ (1/4) c then heightRatio (groupCuspHeight Γ c x hx) else 1

private lemma normInnerCut_lt_quarter : normInnerCut < (1/4 : ℝ) :=
  normInnerCut_le_outer.trans_lt (by norm_num)

theorem classCapFactor_eq_one_not_inner (c : ParabolicCuspClass Γ) (x : OrbitSurface Γ)
    (hx : x ∉ cuspClassRegionAt Γ normInnerCut c) : classCapFactor Γ c x = 1 := by
  classical
  by_cases ho : x ∈ cuspClassRegionAt Γ (1/4) c
  · have hPos := uniform_height_pos (1/4) (by norm_num)
    have hGt := (groupCuspHeight_gt_iff Γ c ho (by norm_num : 0 < (1/4 : ℝ)) le_rfl).mpr ho
    have hLe := le_of_not_gt (fun h => hx ((groupCuspHeight_gt_iff Γ c ho normInnerCut_pos
      normInnerCut_lt_quarter.le).mp h))
    rw [classCapFactor,dite_eq_left ho]
    exact heightRatio_eq_one _ (hPos.trans hGt) (hLe.trans (le_add_of_nonneg_right zero_le_one))
  · simp only [classCapFactor,dite_eq_right ho]

theorem classCapFactor_positive (c : ParabolicCuspClass Γ) (x : OrbitSurface Γ) :
    0 < classCapFactor Γ c x := by
  classical
  by_cases hx : x ∈ cuspClassRegionAt Γ (1/4) c
  · have hGt := (groupCuspHeight_gt_iff Γ c hx (by norm_num : 0 < (1/4 : ℝ)) le_rfl).mpr hx
    rw [classCapFactor,dite_eq_left hx]
    exact heightRatio_positive _ ((uniform_height_pos _ (by norm_num)).trans hGt)
  · simp only [classCapFactor,dite_eq_right hx,zero_lt_one]

private lemma normalized_heightRatio_smooth (P : SL(2, ℝ)) (b : ℝ) (hb : b ≠ 0) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞) (fun z : ℍ => heightRatio ((P⁻¹ • z).im / |b|)) := by
  have hcoe : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ω ((↑) : ℍ → ℂ) :=
    fun z => real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_coe z)
  have hi := Complex.imCLM.contMDiff.comp hcoe
  intro z
  have hP := real_contMDiffAt_of_complex
    (UpperHalfPlane.contMDiff_smul (g:=Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) (by simp) z)
  have hpos : 0 < (P⁻¹ • z).im / |b| := div_pos (P⁻¹ • z).im_pos (abs_pos.mpr hb)
  have hs : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (⊤:ℕ∞)
      (fun v : ℍ => v.im / |b|) (P⁻¹ • z) :=
    ((hi (P⁻¹ • z)).of_le (show (⊤:ℕ∞) ≤ (ω:ℕ∞ω) by simp)).div₀
      contMDiffAt_const (abs_ne_zero.mpr hb)
  have hj := (heightRatio_smoothAt _ hpos).comp_contMDiffAt
      (f := fun v : ℍ => v.im / |b|) hs
  exact hj.comp z (hP.of_le (by simp))

/-- A true local inverse of the original covering supplies the height germ;
off its original closed support the actual coefficient is locally one. -/
theorem classCapFactor_smooth (c : ParabolicCuspClass Γ) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞) (classCapFactor Γ c) := by
  intro x
  by_cases hx : x ∈ closure (cuspClassRegionAt Γ normInnerCut c)
  · have hout := closure_cuspClassRegionAt_subset_quarter Γ _ normInnerCut_pos
      normInnerCut_lt_quarter c hx
    rw [cuspClassRegionAt_representative] at hout
    obtain ⟨z,hz,rfl⟩ := hout
    let l := OrbitSurface.localInverse Γ z
    have hsource : OrbitSurface.projection Γ z ∈ l.source :=
      (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.apply_self_mem_localInverseAt_source
    have hbase : l (OrbitSurface.projection Γ z) = z :=
      (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.localInverseAt_apply_self
    have hl := (real_contMDiffAt_of_complex (OrbitSurface.analyticAt_localInverse Γ z hsource)).of_le
      (show (⊤:ℕ∞) ≤ (ω:ℕ∞ω) by simp)
    have h := ((normalized_heightRatio_smooth (cuspClassFrame Γ c) (cuspClassShift Γ c)
      (cuspClassShift_ne_zero Γ c)) (l (OrbitSurface.projection Γ z))).comp _ hl
    apply h.congr_of_eventuallyEq
    have hnear : ∀ᶠ y in 𝓝 (OrbitSurface.projection Γ z),
        l y ∈ displacementRegion (cuspClassPrimitive Γ c).val (1/4) :=
      l.continuousOn.continuousAt (l.open_source.mem_nhds hsource) |>.eventually
        ((isOpen_displacementRegion _ _).mem_nhds (hbase.symm ▸ hz))
    filter_upwards [l.open_source.mem_nhds hsource,hnear] with y hy hzy
    have hπ : OrbitSurface.projection Γ (l y) = y := by
      simpa only [l,OrbitSurface.localInverse_symm] using l.left_inv hy
    have hy' : OrbitSurface.projection Γ (l y) ∈ cuspClassRegionAt Γ (1/4) c := by
      rw [cuspClassRegionAt_representative]
      exact ⟨l y,hzy,rfl⟩
    change classCapFactor Γ c y = heightRatio (((cuspClassFrame Γ c)⁻¹ • l y).im / |cuspClassShift Γ c|)
    calc
      _ = classCapFactor Γ c (OrbitSurface.projection Γ (l y)) := congrArg (classCapFactor Γ c) hπ.symm
      _ = _ := by rw [classCapFactor,dite_eq_left hy',groupCuspHeight_frame Γ c (l y) hzy hy']
  · apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact classCapFactor_eq_one_not_inner Γ c y (fun h => hy (subset_closure h))

/-- All actual primitive cusp caps appear in this smooth multiplier. -/
def groupCapFactor (x : OrbitSurface Γ) : ℝ :=
  1 + ∑' c : ParabolicCuspClass Γ, (classCapFactor Γ c x - 1)

theorem groupCapFactor_smooth :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞) (groupCapFactor Γ) := by
  classical
  intro x
  obtain ⟨U,hU,hFin⟩ := locallyFinite_deep_cusp_tails Γ normInnerCut_lt_quarter x
  have hEq : groupCapFactor Γ =ᶠ[𝓝 x]
      (fun y => 1 + ∑ c ∈ hFin.toFinset, (classCapFactor Γ c y - 1)) := by
    filter_upwards [hU] with y hy
    unfold groupCapFactor
    congr 1
    apply tsum_eq_sum
    intro c hc
    have hout : y ∉ cuspClassRegionAt Γ normInnerCut c :=
      fun h => hc (hFin.mem_toFinset.mpr ⟨y,subset_closure h,hy⟩)
    rw [classCapFactor_eq_one_not_inner Γ c y hout,sub_self]
  have hS : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞)
      (fun y => 1 + ∑ c ∈ hFin.toFinset, (classCapFactor Γ c y - 1)) :=
    contMDiff_const.add (ContMDiff.sum fun c _ => (classCapFactor_smooth Γ c).sub contMDiff_const)
  exact (hS x).congr_of_eventuallyEq hEq

theorem groupCapFactor_at_actual_cusp (c : ParabolicCuspClass Γ) (x : OrbitSurface Γ)
    (hx : x ∈ cuspClassRegionAt Γ (1/4) c) : groupCapFactor Γ x = classCapFactor Γ c x := by
  classical
  unfold groupCapFactor
  rw [tsum_eq_sum (s := {c})]
  · simp
  intro j hj
  have hjc : c ≠ j := fun h => hj (Finset.mem_singleton.mpr h.symm)
  have ho : x ∉ cuspClassRegionAt Γ normInnerCut j := fun h =>
    Set.disjoint_left.mp (cuspClassQuarterRegions_pairwiseDisjoint Γ hjc) hx
      (closure_cuspClassRegionAt_subset_quarter Γ _ normInnerCut_pos normInnerCut_lt_quarter j (subset_closure h))
  rw [classCapFactor_eq_one_not_inner Γ j x ho,sub_self]

theorem groupCapFactor_positive (x : OrbitSurface Γ) : 0 < groupCapFactor Γ x := by
  classical
  by_cases hx : ∃ c : ParabolicCuspClass Γ, x ∈ cuspClassRegionAt Γ (1/4) c
  · obtain ⟨c,hc⟩ := hx
    rw [groupCapFactor_at_actual_cusp Γ c x hc]
    exact classCapFactor_positive Γ c x
  · have hOne (c : ParabolicCuspClass Γ) : classCapFactor Γ c x = 1 := by
      have hc : x ∉ cuspClassRegionAt Γ (1/4) c := fun h => hx ⟨c,h⟩
      simp only [classCapFactor,dite_eq_right hc]
    simp only [groupCapFactor,hOne,sub_self,tsum_zero,add_zero,zero_lt_one]

/-- Both contributions to the literal original modified area density are
defined and smooth on the entire original quotient, independent of
finiteness of either the cusps or the short waists. -/
def groupModifiedOldFactor (x : OrbitSurface Γ) : ℝ :=
  groupCapFactor Γ x * WP.V5.Spectral.GlobalCollarFactor.groupGlobalFactor Γ x

theorem groupModifiedOldFactor_smooth :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞) (groupModifiedOldFactor Γ) :=
  (groupCapFactor_smooth Γ).mul (WP.V5.Spectral.GlobalCollarFactor.groupGlobalFactor_smooth Γ)

theorem groupModifiedOldFactor_positive (x : OrbitSurface Γ) : 0 < groupModifiedOldFactor Γ x :=
  mul_pos (groupCapFactor_positive Γ x)
    (zero_lt_one.trans_le (WP.V5.Spectral.GlobalCollarFactor.groupGlobalFactor_ge_one Γ x))

end WP.V5.Spectral.CuspRelative
