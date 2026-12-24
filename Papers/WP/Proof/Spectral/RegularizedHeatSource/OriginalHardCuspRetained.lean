import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelRetainedTruncation
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalHardCuspSeam

/-! Literal sharp cusp waves on and beyond the same actual retained
surface used by the original compact geometric trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.AmbientSpectral WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Task2.CriticalMoving

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local notation "D" => C.lift.group
local notation "π" => OrbitSurface.projection D
local notation "Q" => OrbitSurface D
local notation "A" => C.atlas

private theorem original_retained_cusp_height_le
    (Y : ℝ) (j : Fin C.atlas.count) (z : ℍ) (hp : π z∈retainedSourceCuspLocus C Y)
    (q : CuspCosets D A j) : cuspCosetHeight D A j q z≤Y := by
  by_contra! h
  let w : ℍ := (C.atlas.scaling j)⁻¹ • ((q.out : D) : SL(2,ℝ)) • z
  have hw : w.im=cuspCosetHeight D A j q z := rfl
  have hProj : π (C.atlas.scaling j • w)=π z := by
    dsimp [w]
    rw [smul_inv_smul]
    exact OrbitSurface.projection_smul D q.out z
  exact hp (mem_iUnion.mpr ⟨j,C.atlas.scaling j • w,⟨w,show Y<w.im from hw.symm ▸ h,rfl⟩,hProj⟩)

/-- Hard cusp waves at the retained height vanish identically on the
same original retained quotient. -/
theorem original_retained_hard_wave_eq_zero
    (Y : ℝ) (j : Fin C.atlas.count) (s : ℂ) (p : Q) (hp : p∈retainedSourceCuspLocus C Y) :
    originalHardCuspWave D A j s Y p=0 := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective D p
  rw [originalHardCuspWave,cuspProfile_projection,cuspProfileUpstairs]
  have h (q : CuspCosets D A j) : originalHardCuspProfile s Y (cuspCosetHeight D A j q z)=0 :=
    if_neg (not_lt.mpr (original_retained_cusp_height_le C Y j z hp q))
  simp only [h,tsum_zero]

/-- On a larger retained quotient, the same original critical hard wave
is bounded by the square root of the upper physical retained height. -/
theorem original_retained_critical_hard_wave_bound
    {T Y : ℝ} (hT : ∀ i,C.atlas.height i<T)
    (j : Fin C.atlas.count) (s : ℂ) (hs : s.re=1/2) (p : Q)
    (hp : p∈retainedSourceCuspLocus C Y) :
    ‖originalHardCuspWave D A j s T p‖≤Real.sqrt Y := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective D p
  rw [originalHardCuspWave,cuspProfile_projection,cuspProfileUpstairs]
  by_cases hDeep : ∃ q : CuspCosets D A j,C.atlas.height j<cuspCosetHeight D A j q z
  · obtain ⟨q,hq⟩ := hDeep
    rw [tsum_eq_single q]
    · by_cases hQ : T<cuspCosetHeight D A j q z
      · rw [originalHardCuspProfile,if_pos hQ,Complex.norm_cpow_eq_rpow_re_of_pos
          ((C.atlas.height_pos j).trans hq),hs,←Real.sqrt_eq_rpow]
        exact Real.sqrt_le_sqrt (original_retained_cusp_height_le C Y j z hp q)
      · rw [originalHardCuspProfile,if_neg hQ,norm_zero]
        exact Real.sqrt_nonneg _
    · intro k hk
      apply if_neg
      intro hK
      exact hk (deep_cuspCosetHeight_unique D A j ((hT j).trans hK) hq)
  · have h (q : CuspCosets D A j) : originalHardCuspProfile s T (cuspCosetHeight D A j q z)=0 :=
      if_neg (fun hr => hDeep ⟨q,(hT j).trans hr⟩)
    simp only [h,tsum_zero,norm_zero,Real.sqrt_nonneg]

/-- Above both hard cuts their original Eisenstein remainders agree on
each original physical period of the same cusp. -/
theorem original_hard_cut_eisenstein_equal_on_high_period
    (E : Fin C.atlas.count→ℂ→Q→ℂ) (j i : Fin C.atlas.count) (s : ℂ)
    {T S : ℝ} (hT : ∀ k,C.atlas.height k<T) (hS : ∀ k,C.atlas.height k<S)
    (x : ℝ) (hx : x∈Ico (0:ℝ) 1) (y : {y : ℝ // 0<y})
    (hTy : T<y.val) (hSy : S<y.val) :
    let p := Cusps.horocyclePoint D (C.atlas.scaling i) x y
    originalSharpEisenstein D A E j s T p=originalSharpEisenstein D A E j s S p := by
  intro p
  have hY : C.atlas.height i<y.val := (hT i).trans hTy
  have hWave (k : Fin C.atlas.count) (w : ℂ) :
      originalHardCuspWave D A k w T p=originalHardCuspWave D A k w S p := by
    dsimp only [p]
    rw [original_hard_cusp_wave_at_height D A i k w (hT k) x hx y hY,
      original_hard_cusp_wave_at_height D A i k w (hS k) x hx y hY]
    simp [originalHardCuspProfile,hTy,hSy]
  simp only [originalSharpEisenstein,hWave]

end WP.V5.Stage1.RegularizedHeat
