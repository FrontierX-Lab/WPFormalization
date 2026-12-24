import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CuspProfileLift
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialEigenEquation
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialOutgoingTail
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The original cutoff incoming wave has the exact actual tail values.
Subtracting it from the original Eisenstein wave produces an L² remainder. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory
open scoped ContDiff MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

/-- Smooth cutoff interpolation between zero and the original incoming height power. -/
def incomingCuspRadialProfile (s : ℂ) (T y : ℝ) : ℂ :=
  (Real.smoothTransition (y-T) : ℂ) * (y : ℂ)^s

theorem incomingCuspRadialProfile_zero (s : ℂ) {T y : ℝ} (hy : y ≤ T) :
    incomingCuspRadialProfile s T y = 0 := by
  simp [incomingCuspRadialProfile,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy)]

theorem incomingCuspRadialProfile_eq_power (s : ℂ) {T y : ℝ} (hy : T+1 ≤ y) :
    incomingCuspRadialProfile s T y = (y : ℂ)^s := by
  simp [incomingCuspRadialProfile,Real.smoothTransition.one_of_one_le (show 1 ≤ y-T by linarith)]

theorem incomingCuspRadialProfile_smooth (s : ℂ) {T : ℝ} (hT : 0 < T) :
    ContDiff ℝ (⊤ : ℕ∞) (incomingCuspRadialProfile s T) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : 0 < y
  · let g (x : ℝ) : ℂ := (x : ℂ)*Complex.I
    have hG : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.mul contDiff_const
    have hg (x : ℝ) : (g x).im = x := by simp [g]
    have hP := (upstairsHeightPower_contDiffAt s (g y) (by simpa only [hg] using hy) (⊤ : ℕ∞)).comp y
      hG.contDiffAt
    have hP' : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ)^s) y := by
      convert hP using 1
      funext x
      change (x : ℂ)^s = ((g x).im : ℂ)^s
      rw [hg]
    have hX : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (Real.smoothTransition (x-T) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
    exact hX.contDiffAt.mul hP'
  · have hZ : incomingCuspRadialProfile s T =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds ((le_of_not_gt hy).trans_lt hT)] with z hz
      exact incomingCuspRadialProfile_zero s hz.le
    exact contDiffAt_const.congr_of_eventuallyEq hZ

variable (Γ : Subgroup SL(2,ℝ)) (C : Cusps.CuspAtlas Γ)

theorem cuspProfile_zero_of_outside_native_tail (j : Fin C.count) (φ : ℝ → ℂ) {T : ℝ}
    (hT : C.height j < T) (hφ : ∀ y ≤ T, φ y = 0) (w : ActualPDE.Surface Γ)
    (hw : w ∉ range (Cusps.tailMap Γ (C.scaling j) (C.height j) (C.height_pos j))) :
    cuspProfile Γ C j φ w = 0 := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ w
  rw [cuspProfile_projection,cuspProfileUpstairs]
  have h0 (q : CuspCosets Γ C j) : φ (cuspCosetHeight Γ C j q z) = 0 := by
    apply hφ
    by_contra! hQ
    let v := (C.scaling j)⁻¹ • ((q.out : Γ) : SL(2,ℝ)) • z
    have hV : C.height j < v.im := hT.trans hQ
    have hIn := actual_cusp_point_mem_atlas_tail_of_height Γ C j v hV
    have hIn' : OrbitSurface.projection Γ (q.out • z) ∈
        range (Cusps.tailMap Γ (C.scaling j) (C.height j) (C.height_pos j)) := by
      change OrbitSurface.projection Γ (((q.out : Γ) : SL(2,ℝ)) • z) ∈ _
      simpa only [v,smul_inv_smul] using hIn
    exact hw (by simpa only [OrbitSurface.projection_smul] using hIn')
  simp only [h0,tsum_zero]

/-- The exact cutoff incoming wave on the original cofinite quotient. -/
def originalIncomingCuspWave (j : Fin C.count) (s : ℂ) (T : ℝ) : ActualPDE.Surface Γ → ℂ :=
  cuspProfile Γ C j (incomingCuspRadialProfile s T)

variable [IsCancelSMul Γ ℍ]

theorem original_incoming_cusp_wave_smooth (j : Fin C.count) (s : ℂ) {T : ℝ} (hT : C.height j < T) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ (originalIncomingCuspWave Γ C j s T))
      UpperHalfPlane.upperHalfPlaneSet :=
  cuspProfile_zeroExtendedLift_smooth Γ C j (incomingCuspRadialProfile s T) hT
    (fun _ => incomingCuspRadialProfile_zero s) (incomingCuspRadialProfile_smooth s ((C.height_pos j).trans hT))

/-- On every original deep cusp the incoming wave has its exact prescribed
Kronecker label and the actual positive height power. -/
theorem original_incoming_cusp_wave_deep (i j : Fin C.count) (s : ℂ) {T : ℝ} (hT : C.height j < T)
    (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) (y : {y : ℝ // 0 < y})
    (hy : C.height i < y.val) (hY : T+1 ≤ y.val) :
    originalIncomingCuspWave Γ C j s T (Cusps.horocyclePoint Γ (C.scaling i) x y) =
      if i = j then (y.val : ℂ)^s else 0 := by
  by_cases h : i = j
  · subst i
    rw [ite_eq_left rfl]
    change cuspProfile Γ C j (incomingCuspRadialProfile s T)
      (Cusps.horocyclePoint Γ (C.scaling j) x y) = _
    rw [cuspProfile_deep_horocycle Γ C j _ hT (fun _ => incomingCuspRadialProfile_zero s) x y hy,
      incomingCuspRadialProfile_eq_power s hY]
  · rw [ite_eq_right h]
    apply cuspProfile_zero_of_outside_native_tail Γ C j _ hT (fun _ => incomingCuspRadialProfile_zero s)
    intro hJ
    have hI : Cusps.horocyclePoint Γ (C.scaling i) x y ∈
        range (Cusps.tailMap Γ (C.scaling i) (C.height i) (C.height_pos i)) :=
      ⟨⟨(x,y.val),hx,hy⟩,rfl⟩
    exact Set.disjoint_left.mp (C.disjoint i j h) hI hJ

omit [IsCancelSMul Γ ℍ] in
/-- A continuous lift on the positive upper half-plane descends continuously
on the actual quotient topology. -/
theorem continuous_of_zeroExtendedLift_continuousOn {u : ActualPDE.Surface Γ → ℂ}
    (hu : ContinuousOn (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet) : Continuous u := by
  apply (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.continuous_iff.mpr
  have h := hu.comp_continuous UpperHalfPlane.continuous_coe (fun z : ℍ => z.im_pos)
  exact h.congr fun z => by
    change ActualPDE.zeroExtendedLift Γ u (z : ℂ) = u (OrbitSurface.projection Γ z)
    simp only [ActualPDE.zeroExtendedLift,dite_eq_left (show 0 < (z : ℂ).im from z.im_pos)]

/-- The native width-one chart, with the height clamped below its original threshold. -/
def cuspBandMap (i : Fin C.count) (p : ℝ × ℝ) : ActualPDE.Surface Γ :=
  Cusps.horocyclePoint Γ (C.scaling i) p.1
    ⟨max (C.height i) p.2,(C.height_pos i).trans_le (le_max_left _ _)⟩

omit [IsCancelSMul Γ ℍ] in
theorem cuspBandMap_continuous (i : Fin C.count) : Continuous (cuspBandMap Γ C i) := by
  let u (p : ℝ × ℝ) : ℍ := Cusps.upperPoint p.1
    ⟨max (C.height i) p.2,(C.height_pos i).trans_le (le_max_left _ _)⟩
  have h : Continuous u := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + ((max (C.height i) p.2 : ℝ) : ℂ)*Complex.I)
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (continuous_const.max continuous_snd)).mul continuous_const)
  exact (OrbitSurface.continuous_projection Γ).comp ((isometry_smul ℍ (C.scaling i)).continuous.comp h)

variable [DiscreteTopology Γ]

/-- The original Eisenstein eigenfunction minus the same actual quotient
cutoff incoming wave is square-integrable in the whole initial half-plane. -/
theorem initial_eisenstein_minus_incoming_memLp_of_initial
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : InitialEisensteinIdentification Γ C E)
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) (j : Fin C.count) (s : ℂ) (hs : 1 < s.re)
    {T : ℝ} (hT : C.height j < T) :
    MemLp (E j s - originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ) := by
  classical
  have : IsFiniteMeasure (ActualPDE.surfaceArea Γ) := ⟨hArea.lt_top⟩
  let u : ActualPDE.Surface Γ → ℂ := E j s - originalIncomingCuspWave Γ C j s T
  have hU : Continuous u :=
    (continuous_of_zeroExtendedLift_continuousOn Γ (initial_eisenstein_zeroExtendedLift_continuousOn_of_initial Γ C E hE j s hs)).sub
      (continuous_of_zeroExtendedLift_continuousOn Γ (original_incoming_cusp_wave_smooth Γ C j s hT).continuousOn)
  let Y := max 1 (T+1)
  let K := C.core ∪ ⋃ i : Fin C.count,
    cuspBandMap Γ C i '' (Icc (0:ℝ) 1 ×ˢ Icc (C.height i) Y)
  have hK : IsCompact K := C.compact_core.union (isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (cuspBandMap_continuous Γ C i))
  obtain ⟨R,hR⟩ := (hK.image hU.norm).bddAbove
  let A (i : Fin C.count) := |Real.exp s.re * (scatteringMatrix Γ C E (s.re : ℂ) i j).re|
  let B := ∑ i, A i
  refine MemLp.of_bound hU.aestronglyMeasurable (max R B) (ae_of_all _ fun w => ?_)
  by_cases hw : w ∈ K
  · exact (hR (mem_image_of_mem (fun q => ‖u q‖) hw)).trans (le_max_left _ _)
  · have hW : w ∈ univ \ C.core := ⟨mem_univ _, fun h => hw (Or.inl h)⟩
    rw [C.exterior] at hW
    obtain ⟨i,p,rfl⟩ := mem_iUnion.mp hW
    let y : {y : ℝ // 0 < y} := ⟨p.val.2,(C.height_pos i).trans p.property.2⟩
    have hY : Y < y.val := by
      by_contra! hL
      apply hw
      exact Or.inr (mem_iUnion.mpr ⟨i,p.val,⟨⟨p.property.1.1,p.property.1.2.le⟩,
          ⟨p.property.2.le,hL⟩⟩,(by simp [cuspBandMap,Cusps.tailMap,max_eq_right p.property.2.le])⟩)
    have hX : p.val.1 ∈ Icc (0:ℝ) 1 := ⟨p.property.1.1,p.property.1.2.le⟩
    have hY1 : 1 ≤ y.val := (le_max_left _ _).trans hY.le
    have hY2 : T+1 ≤ y.val := (le_max_right _ _).trans hY.le
    have hPoint : u (Cusps.tailMap Γ (C.scaling i) (C.height i) (C.height_pos i) p) =
        initialOutgoingCuspValue Γ C i j E s p.val.1 y := by
      change E j s (Cusps.horocyclePoint Γ (C.scaling i) p.val.1 y) -
        originalIncomingCuspWave Γ C j s T (Cusps.horocyclePoint Γ (C.scaling i) p.val.1 y) = _
      rw [original_incoming_cusp_wave_deep Γ C i j s hT p.val.1 p.property.1 y p.property.2 hY2]
      rfl
    have hB := initial_outgoing_cusp_value_bound_of_initial Γ C i j E hE s hs p.val.1 hX y hY1
    have hP : y.val^(1-s.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by linarith)
    have hA : 0 ≤ A i := abs_nonneg _
    calc
      _ = ‖initialOutgoingCuspValue Γ C i j E s p.val.1 y‖ := congrArg norm hPoint
      _ ≤ Real.exp s.re * (scatteringMatrix Γ C E (s.re : ℂ) i j).re * y.val^(1-s.re) := hB
      _ ≤ A i * y.val^(1-s.re) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg y.property.le _)
      _ ≤ A i := mul_le_of_le_one_right hA hP
      _ ≤ B := Finset.single_le_sum (fun k _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ max R B := le_max_right _ _

theorem initial_eisenstein_minus_incoming_memLp
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : EisensteinIdentification Γ C E)
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) (j : Fin C.count) (s : ℂ) (hs : 1 < s.re)
    {T : ℝ} (hT : C.height j < T) :
    MemLp (E j s - originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ) :=
  initial_eisenstein_minus_incoming_memLp_of_initial Γ C E hE.1 hArea j s hs hT

#print axioms original_incoming_cusp_wave_smooth
#print axioms original_incoming_cusp_wave_deep
#print axioms initial_eisenstein_minus_incoming_memLp

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
