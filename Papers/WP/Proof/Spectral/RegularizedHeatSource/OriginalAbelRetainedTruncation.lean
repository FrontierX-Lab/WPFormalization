import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelGeometricTrace
import Papers.WP.Proof.Spectral.Huang.AmbientSource.UniformAbelKernel

/-! The common original compact cut on the quotient for the pointwise
spectral diagonal and its geometric native fundamental-domain integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ContDiff

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.AmbientSpectral WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.DetectorProof

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local notation "D" => C.lift.group
local notation "π" => OrbitSurface.projection D
local notation "Q" => OrbitSurface D
local notation "μ" => OrbitSurface.area D

/-- The literal retained quotient is compact, by the original atlas's
compact core and the finitely many closed physical low rectangles. -/
theorem original_labelled_retained_compact (Y : ℝ) (_hY : ∀ i,C.atlas.height i≤Y) :
    IsCompact (retainedSourceCuspLocus C Y) := by
  let U (i : Fin C.atlas.count) (p : ℝ×ℝ) : ℍ :=
    Cusps.upperPoint p.1 ⟨max p.2 (C.atlas.height i),
      (C.atlas.height_pos i).trans_le (le_max_right _ _)⟩
  let P (i : Fin C.atlas.count) (p : ℝ×ℝ) : Q := π (C.atlas.scaling i • U i p)
  let K (i : Fin C.atlas.count) := Icc (0:ℝ) 1×ˢ Icc (C.atlas.height i) Y
  have hU (i : Fin C.atlas.count) : Continuous (U i) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    have he : ((↑) : ℍ→ℂ) ∘ U i =
        fun p : ℝ×ℝ => Complex.equivRealProdCLM.symm (p.1,max p.2 (C.atlas.height i)) := by
      funext p
      apply Complex.ext <;> simp [U,Cusps.upperPoint]
    rw [he]
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (continuous_snd.max continuous_const))
  have hP (i : Fin C.atlas.count) : Continuous (P i) :=
    (OrbitSurface.continuous_projection D).comp ((isometry_smul ℍ (C.atlas.scaling i)).continuous.comp (hU i))
  have hK : IsCompact (C.atlas.core ∪ ⋃ i,P i '' K i) :=
    C.atlas.compact_core.union (isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image (hP i))
  apply hK.of_isClosed_subset (isOpen_compl_iff.mp (isOpen_compl_retainedSourceCuspLocus C Y))
  intro p hp
  by_cases hp' : p∈C.atlas.core
  · exact Or.inl hp'
  · right
    have hTail : p∈⋃ i, range (Cusps.tailMap D (C.atlas.scaling i)
        (C.atlas.height i) (C.atlas.height_pos i)) :=
      C.atlas.exterior ▸ (show p∈univ \ C.atlas.core from ⟨mem_univ p,hp'⟩)
    obtain ⟨i,z,rfl⟩ := mem_iUnion.mp hTail
    let q : ℍ := Cusps.upperPoint z.val.1
      ⟨z.val.2,(C.atlas.height_pos i).trans z.property.2⟩
    have hLow : z.val.2≤Y := by
      by_contra! hHigh
      exact hp (mem_iUnion.mpr ⟨i,C.atlas.scaling i • q,⟨q,by simpa [q,Cusps.upperPoint] using hHigh,rfl⟩,rfl⟩)
    have hUeq : U i z.val=q := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · simp [U,q,Cusps.upperPoint]
      · simp [U,q,Cusps.upperPoint,max_eq_left z.property.2.le]
    apply mem_iUnion.mpr
    refine ⟨i,z.val,⟨⟨z.property.1.1,z.property.1.2.le⟩,z.property.2.le,hLow⟩,?_⟩
    change π (C.atlas.scaling i • U i z.val)=π (C.atlas.scaling i • q)
    rw [hUeq]

/-- The actual retained diagonal has the same fundamental-domain integral
used by the original geometric trace. -/
theorem original_labelled_retained_abel_diagonal
    (f : ℝ→ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hEven : Function.Even f)
    (T Y : ℝ) (hT : 0≤T) (hSupp : ∀ u>T,f u=0) :
    let E := retainedSourceCuspLocus C Y
    let F := OrbitSurface.fundamentalDomain D
    (∫ p in E,orbitAbelKernel D f p p ∂μ) =
      ∫ z in F, ∑' a : D, E.indicator (fun _ => (1:ℝ)) (π z)*radialKernel f (dist z (a • z)) := by
  intro E F
  let J (p : Q) := E.indicator (fun p => orbitAbelKernel D f p p) p
  let ν := (volume : Measure ℍ).restrict F
  have hE : MeasurableSet E := (isOpen_compl_retainedSourceCuspLocus C Y).measurableSet.of_compl
  have hCont := (continuous_orbitAbelKernel D f hf hEven T hT hSupp).comp
    (continuous_id.prodMk continuous_id)
  have hMeas : Measurable J := hCont.measurable.indicator hE
  have hMap : MeasurePreserving π ν μ :=
    ⟨OrbitSurface.measurable_projection D,
      (OrbitSurface.area_eq_map_restrict D (OrbitSurface.isFundamentalDomain D)).symm⟩
  rw [←integral_indicator hE]
  change (∫ p,J p ∂μ)=_
  calc
    _ = ∫ z,J (π z) ∂ν := by
      rw [←hMap.map_eq]
      exact integral_map hMap.measurable.aemeasurable hMeas.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      dsimp only
      rw [tsum_mul_left]
      by_cases hz : π z∈E <;>
        simp [J,hz,orbitAbelKernel_projection,periodizedAbelKernel]
      exact tsum_congr fun a => rfl

end WP.V5.Stage1.RegularizedHeat
