import Papers.WP.Proof.Spectral.EisensteinConstantTerm.IncomingCuspWave
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.CuspAtlasCount
import Papers.WP.Proof.Geometry.CompactConvexNoParabolic
import Papers.WP.Proof.Geometry.ParabolicClosedHeight

/-! Compact source support is uniformly separated from all sufficiently
deep original cusp cutoff profiles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter Metric
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelModes
open WP.V5.Stage1.RegularizedHeat.CuspAtlasCount WP.V5.Stage1.RegularizedHeat.SourceProposal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

variable (C : Cusps.CuspAtlas Γ)

/-- On every compact subset the original physical cusp heights are
bounded in all specified atlas labels, independently of horizontal phase. -/
theorem exists_uniform_compact_source_cusp_height
    {K : Set (ActualPDE.Surface Γ)} (hK : IsCompact K) :
    ∃ T₀ : ℝ, 0<T₀ ∧ (∀ i, C.height i≤T₀) ∧
      ∀ (i : Fin C.count) (z : ℍ), OrbitSurface.projection Γ (C.scaling i • z)∈K → z.im≤T₀ := by
  classical
  let U := OrbitSurface.projection Γ ⁻¹' K
  have hU : Invariant Γ U := by
    intro a z hz
    change OrbitSurface.projection Γ (a • z)∈K
    rw [OrbitSurface.projection_smul]
    exact hz
  have hImage : imageDomain Γ U=K :=
    Set.image_preimage_eq _ (OrbitSurface.projection_surjective Γ)
  obtain ⟨δ,hδ,hGap⟩ :=
    exists_uniform_domain_displacement_gap Γ U UpperHalfPlane.I hU (hImage.symm ▸ hK)
  let ε := δ/4
  have hε : 0<ε := div_pos hδ (by norm_num)
  let B := 1/(2*Real.sinh ε)
  have hBP : 0<B := one_div_pos.mpr (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hε))
  have hB (i : Fin C.count) (z : ℍ)
      (hz : OrbitSurface.projection Γ (C.scaling i • z)∈K) : z.im≤B := by
    by_contra! hgt
    have hFr := generator_inFrame Γ C i
    have hSub := (parabolic_closed_displacement_coordinate_height (C.scaling i)
      (C.generator i) 1 hFr one_ne_zero ε hε (C.scaling i • z)).mpr
    have hDisp := hSub (by
      change Real.log (|1|/(2*Real.sinh ε)) ≤ Real.log ((C.scaling i)⁻¹ • (C.scaling i • z)).im
      rw [abs_one,inv_smul_smul]
      exact Real.log_le_log hBP hgt.le)
    have hMin := hGap (C.scaling i • z) hz (C.generator i) (generator_primitive Γ C i).1
    change δ ≤ dist (C.scaling i • z) ((C.generator i : SL(2,ℝ)) • (C.scaling i • z)) at hMin
    dsimp only [ε] at hDisp
    linarith
  let T₀ := 1+B+∑ i, C.height i
  have hSum : 0≤∑ i, C.height i := Finset.sum_nonneg fun i _ => (C.height_pos i).le
  have hEach (i : Fin C.count) : C.height i≤T₀ := by
    have h := Finset.single_le_sum (fun i _ => (C.height_pos i).le) (Finset.mem_univ i)
    dsimp only [T₀]
    linarith
  refine ⟨T₀,by dsimp only [T₀]; linarith,hEach,?_⟩
  exact fun i z hz => (hB i z hz).trans (by dsimp only [T₀]; linarith)

/-- A compactly supported original smooth source is disjoint from every
incoming cutoff profile whose cutoff is chosen sufficiently deep. -/
theorem exists_compact_source_cusp_cutoff
    (g : ActualPDE.Surface Γ→ℂ) (hK : HasCompactSupport g) :
    ∃ (T₀ : ℝ) (hY₀ : 0<T₀), (∀ i, C.height i≤T₀) ∧
      (∀ i : Fin C.count, ∀ r : ℝ, 0<r → ∀ t : ℝ,
        g (OrbitSurface.projection Γ (C.scaling i • logarithmicCuspPoint T₀ hY₀ (r,t)))=0) ∧
      ∀ T : ℝ, T₀<T → ∀ i p, g p=0 ∨ ∀ s, originalIncomingCuspWave Γ C i s T p=0 := by
  obtain ⟨T₀,hT₀,hAtlas,hBound⟩ := exists_uniform_compact_source_cusp_height Γ C hK
  refine ⟨T₀,hT₀,hAtlas,?_,?_⟩
  · intro i r hr t
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hLe := hBound i (logarithmicCuspPoint T₀ hT₀ (r,t)) h
    change T₀*Real.exp r ≤ T₀ at hLe
    exact (not_le_of_gt (lt_mul_of_one_lt_right hT₀ (Real.one_lt_exp_iff.mpr hr))) hLe
  · intro T hT i p
    by_cases h : g p=0
    · exact Or.inl h
    · right
      intro s
      obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
      change cuspProfile Γ C i (incomingCuspRadialProfile s T) (OrbitSurface.projection Γ z)=0
      rw [cuspProfile_projection,cuspProfileUpstairs]
      have hZero (q : CuspCosets Γ C i) : incomingCuspRadialProfile s T (cuspCosetHeight Γ C i q z)=0 := by
        let w := (C.scaling i)⁻¹ • ((q.out : Γ) : SL(2,ℝ)) • z
        have hMem : OrbitSurface.projection Γ (C.scaling i • w)∈tsupport g := by
          rw [show C.scaling i • w=((q.out : Γ) : SL(2,ℝ)) • z by simp only [w,smul_inv_smul]]
          rw [show OrbitSurface.projection Γ (((q.out : Γ) : SL(2,ℝ)) • z)=
            OrbitSurface.projection Γ z from OrbitSurface.projection_smul Γ q.out z]
          exact subset_tsupport _ h
        exact incomingCuspRadialProfile_zero s ((hBound i w hMem).trans hT.le)
      simp only [hZero,tsum_zero]

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
