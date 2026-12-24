import Papers.WP.Proof.Spectral.Huang.AmbientSource.GeometricTrace
import Papers.WP.Proof.Geometry.ActualUniformCusps.Generators
import Papers.WP.Proof.Geometry.UnitCuspGeometry
import Papers.WP.Proof.Geometry.CoherentSL.Area

/-! The geometric area of the actual common truncation in the
same width-one source frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps WP.V5.Stage1.CoherentLift
open Set Function MeasureTheory WP.V5.Spectral.DetectorProof
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

variable {Γ : Representation.SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- A whole labeled cusp tail is covered by its exact width-one period cell. -/
theorem source_cusp_period_image_at_height (j : Fin C.atlas.count) (Y : ℝ) :
    OrbitSurface.projection C.lift.group ''
        ((fun z : ℍ => C.atlas.scaling j • z) '' horoballStrip 1 Y) =
      OrbitSurface.projection C.lift.group ''
        ((fun z : ℍ => C.atlas.scaling j • z) '' {z : ℍ | Y < z.im}) := by
  apply Set.Subset.antisymm
  · exact image_mono (image_mono fun _ hz => hz.2)
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    let x := Int.fract z.re
    let q := Cusps.upperPoint x ⟨z.im,z.im_pos⟩
    have hq : q ∈ horoballStrip 1 Y := by
      change q.re ∈ Ico 0 1 ∧ Y < q.im
      simpa only [q,Cusps.upperPoint,UpperHalfPlane.re,UpperHalfPlane.im,Complex.add_re,
        Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,mul_one,zero_add,add_zero] using
        (show x ∈ Ico 0 1 ∧ Y < z.im from ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,hz⟩)
    refine ⟨C.atlas.scaling j • q,⟨q,hq,rfl⟩,?_⟩
    have hp : Function.Periodic (fun t : ℝ =>
        Cusps.horocyclePoint C.lift.group (C.atlas.scaling j) t ⟨z.im,z.im_pos⟩) 1 :=
      fun t => C.atlas.periodOne j t _
    have hzpoint : Cusps.upperPoint z.re ⟨z.im,z.im_pos⟩ = z := by
      apply UpperHalfPlane.ext
      exact Complex.re_add_im (z : ℂ)
    simpa only [q,x,Cusps.horocyclePoint,Int.fract,mul_one,hzpoint] using
      hp.sub_int_mul_eq (x := z.re) (Int.floor z.re)

/-- The same native projection is injective on each labeled width-one period
cell from height one upwards. -/
theorem source_cusp_period_injective (j : Fin C.atlas.count) (Y : ℝ) (hY : 1 ≤ Y) :
    InjOn (OrbitSurface.projection C.lift.group)
      ((fun z : ℍ => C.atlas.scaling j • z) '' horoballStrip 1 Y) := by
  have hP : C.atlas.generator j ∈ primitiveParabolics C.lift.group :=
    ⟨(generator_primitive C j).1,generator_abs_trace C j,(generator_primitive C j).2⟩
  have hStrip : horoballStrip 1 Y ⊆ horoballStrip 1 1 :=
    fun _ hz => ⟨hz.1,hY.trans_lt hz.2⟩
  exact (actual_unit_cusp_period_injective C.lift.group (C.atlas.scaling j)
    (C.atlas.generator j) hP (generator_signed_frame C j)).mono (image_mono hStrip)

/-- Distinct labeled cusp tails on this quotient are disjoint whenever their
common cutoff height is at least one. -/
theorem source_cusp_height_disjoint (Y : ℝ) (hY : 1 ≤ Y) :
    Pairwise (Disjoint on fun j : Fin C.atlas.count => OrbitSurface.projection C.lift.group ''
      ((fun z : ℍ => C.atlas.scaling j • z) '' {z : ℍ | Y < z.im})) := by
  let P j := C.atlas.scaling j
  let T j := OrbitSurface.projection C.lift.group ''
    ((fun z : ℍ => P j • z) '' {z : ℍ | Y < z.im})
  have hP (j : Fin C.atlas.count) : C.atlas.generator j ∈ primitiveParabolics C.lift.group :=
    ⟨(generator_primitive C j).1,generator_abs_trace C j,(generator_primitive C j).2⟩
  have hPeriod (j : Fin C.atlas.count) : T j =
      OrbitSurface.projection C.lift.group '' ((fun z : ℍ => P j • z) '' horoballStrip 1 Y) :=
    (source_cusp_period_image_at_height C j Y).symm
  have hStrip : horoballStrip 1 Y ⊆ horoballStrip 1 1 :=
    fun _ hz => ⟨hz.1,hY.trans_lt hz.2⟩
  intro i j hij
  have hDistinct : ¬ ∃ b : C.lift.group, C.atlas.generator j =
      b * C.atlas.generator i * b⁻¹ ∨ C.atlas.generator j = b * (C.atlas.generator i)⁻¹ * b⁻¹ := by
    rintro ⟨b,hb|hb⟩
    · exact C.peripheral.distinct _ _ (fun h => hij (C.labels.symm.injective h))
        ⟨C.lift.equivalence b,Or.inl (by
          simpa only [map_mul,map_inv,generator_peripheral] using congrArg C.lift.equivalence hb)⟩
    · exact C.peripheral.distinct _ _ (fun h => hij (C.labels.symm.injective h))
        ⟨C.lift.equivalence b,Or.inr (by
          simpa only [map_mul,map_inv,generator_peripheral] using congrArg C.lift.equivalence hb)⟩
  change Disjoint (T i) (T j)
  rw [hPeriod i,hPeriod j]
  exact (actual_distinct_unit_cusp_disjoint C.lift.group (P i) (P j) _ _ (hP i) (hP j)
    (generator_signed_frame C i) (generator_signed_frame C j) hDistinct).mono
    (image_mono (image_mono hStrip)) (image_mono (image_mono hStrip))

private theorem source_tail_area
    (Y : ℝ) (hY : 1 ≤ Y) :
    IsOpen (⋃ j : Fin C.atlas.count, OrbitSurface.projection C.lift.group ''
      ((fun z : ℍ => C.atlas.scaling j • z) '' {z : ℍ | Y < z.im})) ∧
    OrbitSurface.area C.lift.group (⋃ j : Fin C.atlas.count, OrbitSurface.projection C.lift.group ''
      ((fun z : ℍ => C.atlas.scaling j • z) '' {z : ℍ | Y < z.im})) =
      ENNReal.ofReal ((n : ℝ) / Y) := by
  let P j := C.atlas.scaling j
  let T j := OrbitSurface.projection C.lift.group ''
    ((fun z : ℍ => P j • z) '' {z : ℍ | Y < z.im})
  have hPos : 0 < Y := zero_lt_one.trans_le hY
  have hPeriod (j : Fin C.atlas.count) : T j =
      OrbitSurface.projection C.lift.group '' ((fun z : ℍ => P j • z) '' horoballStrip 1 Y) :=
    (source_cusp_period_image_at_height C j Y).symm
  have hOpen (j : Fin C.atlas.count) : IsOpen (T j) :=
    (OrbitSurface.isOpenQuotientMap_projection C.lift.group).isOpenMap _
      ((Homeomorph.smul (P j) : ℍ ≃ₜ ℍ).isOpenMap _
        (isOpen_lt continuous_const UpperHalfPlane.continuous_im))
  have hArea (j : Fin C.atlas.count) : OrbitSurface.area C.lift.group (T j) =
      ENNReal.ofReal (1 / Y) := by
    rw [hPeriod j]
    have hm : MeasurableSet ((fun z : ℍ => P j • z) '' horoballStrip 1 Y) :=
      (Homeomorph.smul (P j) : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr
        (measurableSet_horoballStrip _ _)
    rw [OrbitSurface.area_image C.lift.group hm (source_cusp_period_injective C j Y hY)]
    change volume ((Matrix.SpecialLinearGroup.mapGL ℝ (P j)) • horoballStrip 1 Y) = _
    rw [measure_smul,volume_horoballStrip _ _ hPos]
  refine ⟨isOpen_iUnion hOpen,?_⟩
  change OrbitSurface.area C.lift.group (⋃ j,T j) = _
  have hCount : C.atlas.count = n := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr C.labels).symm
  have hDis : Pairwise (Disjoint on T) := source_cusp_height_disjoint C Y hY
  rw [measure_iUnion hDis (fun j => (hOpen j).measurableSet)]
  simp only [hArea,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hCount,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg n),mul_one_div]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

/-- All points removed by the literal cutoff lie in an open union of
the labeled width-one cusp tails, of total area exactly (n/Y). -/
theorem source_cutoff_compl_area (Y : ℝ) (hY : 1 ≤ Y) :
    IsOpen (sourceCutoffSet A B W g n hs X Y)ᶜ ∧
    (A.model g n X).surface.area (sourceCutoffSet A B W g n hs X Y)ᶜ =
      ENNReal.ofReal ((n : ℝ) / Y) := by
  let := Representation.metricSpaceFromSpecification (B.group g n hs X) (B.geometry g n hs X)
  let C := (W.typeData g n hs).sourceCusps X
  let S := (A.model g n X).surface
  let E := WP.V5.Stage1.CoherentLift.sourceIsometry S (hc g n X) C.lift
  let U := ⋃ j : Fin C.atlas.count, OrbitSurface.projection C.lift.group ''
    ((fun z : ℍ => C.atlas.scaling j • z) '' {z : ℍ | Y < z.im})
  obtain ⟨hOpen,hArea⟩ := source_tail_area C Y hY
  have hIdent (j : Fin n) (x y : ℝ) (hy : 0 < y) :
      B.pointIsometry g n hs X (E (OrbitSurface.projection C.lift.group
          (C.atlas.scaling (C.labels j) • Cusps.upperPoint x ⟨y,hy⟩))) =
        fullCuspPoint C j x y hy := by
    change B.pointIsometry g n hs X (S.project
        (C.atlas.scaling (C.labels j) • Cusps.upperPoint x ⟨y,hy⟩)) = _
    rw [B.pointIsometry_projection]
    rfl
  have hCut : (sourceCutoffSet A B W g n hs X Y)ᶜ = E '' U := by
    ext x
    constructor
    · intro hx
      change ¬ (∀ j : Fin n,∀ a b : ℝ,∀ hb : 0 < b,Y < b →
        B.pointIsometry g n hs X x ≠ fullCuspPoint C j a b hb) at hx
      push Not at hx
      obtain ⟨j,a,b,hb,hYb,he⟩ := hx
      refine ⟨OrbitSurface.projection C.lift.group
        (C.atlas.scaling (C.labels j) • Cusps.upperPoint a ⟨b,hb⟩),?_,?_⟩
      · refine mem_iUnion.mpr ⟨C.labels j,_,⟨Cusps.upperPoint a ⟨b,hb⟩,?_,rfl⟩,rfl⟩
        change Y < (Cusps.upperPoint a ⟨b,hb⟩).im
        simpa only [Cusps.upperPoint,UpperHalfPlane.im,Complex.add_im,Complex.mul_im,
          Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_add,
          add_zero] using hYb
      · exact (B.pointIsometry g n hs X).injective ((hIdent j a b hb).trans he.symm)
    · rintro ⟨p,hp,rfl⟩ hAll
      obtain ⟨j,_,⟨z,hz,rfl⟩,rfl⟩ := mem_iUnion.mp hp
      let i := C.labels.symm j
      have hj : C.labels i = j := C.labels.apply_symm_apply j
      have hzpoint : Cusps.upperPoint z.re ⟨z.im,z.im_pos⟩ = z := by
        apply UpperHalfPlane.ext
        exact Complex.re_add_im (z : ℂ)
      apply hAll i z.re z.im z.im_pos hz
      simpa only [hj,hzpoint] using hIdent i z.re z.im z.im_pos
  rw [hCut]
  have hImageOpen : IsOpen (E '' U) := E.toHomeomorph.isOpenMap _ hOpen
  refine ⟨hImageOpen,?_⟩
  have hPreserving := WP.V5.Stage1.CoherentLift.sourceIsometry_area S (hc g n X) C.lift
  rw [← hPreserving.measure_preimage hImageOpen.measurableSet.nullMeasurableSet, preimage_image_eq _ E.injective]
  exact hArea

/-- The exact retained area of the common trace cutoff, with the topological
area recovered by the existing Gauss--Bonnet proof. -/
theorem source_cutoff_area (Y : ℝ) (hY : 1 ≤ Y) :
    MeasurableSet (sourceCutoffSet A B W g n hs X Y) ∧
    ((A.model g n X).surface.area (sourceCutoffSet A B W g n hs X Y)).toReal =
      surfaceArea g n - (n : ℝ) / Y := by
  let S := (A.model g n X).surface
  let T := sourceCutoffSet A B W g n hs X Y
  obtain ⟨hO,hC⟩ := source_cutoff_compl_area A B W g n hs X Y hY
  have hT : MeasurableSet T := hO.measurableSet.of_compl
  have hA : S.area univ = ENNReal.ofReal (surfaceArea g n) :=
    (B.area_eq_source g n hs X).symm.trans (B.actualArea g n hs X)
  have hPos : 0 ≤ surfaceArea g n := by
    have h : (2 : ℝ) < 2*(g : ℝ)+(n : ℝ) := by exact_mod_cast hs
    exact mul_nonneg (by positivity) (by linarith)
  have hCpos : 0 ≤ (n : ℝ) / Y := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hY)
  have hFinite : S.area T ≠ ⊤ := ne_top_of_le_ne_top S.finite_area (measure_mono (subset_univ _))
  have hCf : S.area Tᶜ ≠ ⊤ := ne_top_of_le_ne_top S.finite_area (measure_mono (subset_univ _))
  have hSum := measure_add_measure_compl hT (μ := S.area)
  have hReal := congrArg ENNReal.toReal hSum
  rw [ENNReal.toReal_add hFinite hCf,hA,hC,ENNReal.toReal_ofReal hPos,
    ENNReal.toReal_ofReal hCpos] at hReal
  exact ⟨hT,eq_sub_of_add_eq hReal⟩

end WP.V5.AmbientSpectral
