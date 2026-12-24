import Papers.WP.Proof.Geometry.CuspOpeningRetainedWedge
import Papers.WP.Proof.Geometry.ActualFramedCyclicWeak.ActualMoebiusWeakEnergy

/-! The exact retained wedge is charged against the same upper-half-plane
area and physical energy as the surviving old tiles. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.CuspOpening
open WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

def nativeOpeningWedge (d : ℝ) : Set ℍ :=
  (fun z : ℍ => (z.im,z.re)) ⁻¹' openingRetainedWedge d

private theorem continuous_wedge_coords : Continuous (fun z : ℍ => (z.im,z.re)) :=
  UpperHalfPlane.continuous_im.prodMk UpperHalfPlane.continuous_re

theorem isOpen_nativeOpeningWedge (d : ℝ) : IsOpen (nativeOpeningWedge d) :=
  continuous_wedge_coords.isOpen_preimage _ (isOpen_openingRetainedWedge d)

theorem native_opening_wedge_coords_measurePreserving (d : ℝ) :
    MeasurePreserving (fun z : ℍ => (z.im,z.re)) (volume.restrict (nativeOpeningWedge d))
      (((volume : Measure Plane).restrict (openingRetainedWedge d)).withDensity
        (fun p => ENNReal.ofReal (1/p.1^2))) := by
  let c (z : ℍ) := (z.im,z.re)
  let E : Plane ≃ᵐ ℂ := MeasurableEquiv.prodComm.trans Complex.measurableEquivRealProd.symm
  have hSwap : MeasurePreserving (fun p : Plane => (p.2,p.1))
      (volume : Measure Plane) (volume : Measure Plane) := by
    change MeasurePreserving Prod.swap (volume.prod volume) (volume.prod volume)
    exact Measure.measurePreserving_swap
  have hE : MeasurePreserving E volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm.comp hSwap
  have hc : Measurable c := continuous_wedge_coords.measurable
  refine ⟨hc,?_⟩
  ext T hT
  change Measure.map c (volume.restrict (nativeOpeningWedge d)) T = _
  rw [Measure.map_apply hc hT,Measure.restrict_apply (hc hT),
    withDensity_apply _ hT,Measure.restrict_restrict hT,UpperHalfPlane.volume_eq_lintegral]
  have hImage : UpperHalfPlane.coe '' (c ⁻¹' T ∩ nativeOpeningWedge d) =
      E '' (T ∩ openingRetainedWedge d) := by
    ext w
    constructor
    · rintro ⟨z,⟨hz,hW⟩,rfl⟩
      exact ⟨c z,⟨hz,hW⟩,by apply Complex.ext <;> rfl⟩
    · rintro ⟨p,⟨hp,hW⟩,rfl⟩
      have hy : 0 < p.1 := hW.1.1.1
      let z : ℍ := ⟨⟨p.2,p.1⟩,hy⟩
      exact ⟨z,⟨hp,hW⟩,by apply Complex.ext <;> rfl⟩
  rw [hImage,← hE.setLIntegral_comp_emb E.measurableEmbedding]
  simp_rw [WP.Geometry.HyperbolicArea.density_eq_ofReal]
  rfl

theorem native_opening_wedge_area_eq (d : ℝ) :
    volume (nativeOpeningWedge d) =
      ∫⁻ p in openingRetainedWedge d, ENNReal.ofReal (1/p.1^2) := by
  have h := congrArg (fun μ : Measure Plane => μ univ)
    (native_opening_wedge_coords_measurePreserving d).map_eq
  simpa only [Measure.map_apply continuous_wedge_coords.measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using h

/-- Conformal invariance on the actual retained region cancels the
physical y² against the true Poincare y⁻² measure. -/
theorem native_opening_wedge_energy_eq {d : ℝ} (hd : 0 < d)
    (hDR : d*openingAxisRadius d ≤ 1/4)
    {f : ℝ → ℝ} {M : NNReal} (hM : LipschitzWith M f) :
    let trace := logOpeningTrace f
    let F (p : Plane) := wedgeInterpolation d trace p.2 p.1
    let gx (p : Plane) := ((lineDeriv ℝ F (p.2,p.1) (0,1):ℝ):ℂ)
    let gy (p : Plane) := ((lineDeriv ℝ F (p.2,p.1) (1,0):ℝ):ℂ)
    actualWeakPieceEnergy (nativeOpeningWedge d) gx gy =
      ∫⁻ p in openingRetainedWedge d, ENNReal.ofReal (wedgeGradientSquared d trace p.2 p.1) := by
  let W := openingRetainedWedge d
  let trace := logOpeningTrace f
  let F (p : Plane) := wedgeInterpolation d trace p.2 p.1
  let α (p : Plane) := ((lineDeriv ℝ F p (1,0):ℝ):ℂ)
  let β (p : Plane) := ((lineDeriv ℝ F p (0,1):ℝ):ℂ)
  let ρ := (volume : Measure Plane).restrict W
  let w (p : Plane) := ENNReal.ofReal (1/p.1^2)
  let G (p : Plane) := ENNReal.ofReal (p.1^2 * (‖β p‖^2 + ‖α p‖^2))
  have hWeak : WeakGradientOn W (fun p => (F p:ℂ)) α β :=
    opening_retained_wedge_weak_gradient hd hDR hM
  have hG : AEMeasurable G ρ := by
    have hα : AEMeasurable α ρ := hWeak.2.1.aestronglyMeasurable.aemeasurable
    have hβ : AEMeasurable β ρ := hWeak.2.2.1.aestronglyMeasurable.aemeasurable
    exact ((continuous_fst.measurable.pow_const 2).aemeasurable.mul
      ((hβ.norm.pow_const 2).add (hα.norm.pow_const 2))).ennreal_ofReal
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hMw : AEMeasurable G (ρ.withDensity w) := hG.mono_ac (withDensity_absolutelyContinuous _ _)
  have hm := native_opening_wedge_coords_measurePreserving d
  change (∫⁻ z in nativeOpeningWedge d, G (z.im,z.re)) =
    ∫⁻ p in W, ENNReal.ofReal (wedgeGradientSquared d trace p.2 p.1)
  have hMap : (∫⁻ z in nativeOpeningWedge d, G (z.im,z.re)) = ∫⁻ p, G p ∂ρ.withDensity w := by
    rw [← hm.map_eq]
    exact (lintegral_map' (by rw [hm.map_eq]; exact hMw) hm.measurable.aemeasurable).symm
  rw [hMap,lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable hG]
  apply setLIntegral_congr_fun (isOpen_openingRetainedWedge d).measurableSet
  intro p hp
  have hy : 0 < p.1 := hp.1.1.1
  change ENNReal.ofReal (1/p.1^2) * ENNReal.ofReal (p.1^2*(‖β p‖^2+‖α p‖^2)) = _
  rw [←ENNReal.ofReal_mul (by positivity),←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hy.ne'),one_mul]
  simp only [α,β,F,lineDeriv_interpolation_height,lineDeriv_interpolation_horizontal,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,wedgeGradientSquared]

/-- The derivative of the globally pasted function agrees with the
retained interpolation on its whole open physical wedge. -/
theorem native_opening_wedge_pasted_energy_eq {d : ℝ} (hd : 0 < d)
    (hDR : d*openingAxisRadius d ≤ 1/4)
    {f : ℝ → ℝ} {M : NNReal} (hM : LipschitzWith M f)
    (F : Plane → ℝ)
    (hEq : EqOn F (fun p => wedgeInterpolation d (logOpeningTrace f) p.1 p.2)
      (Prod.swap ⁻¹' openingRetainedWedge d)) :
    actualWeakPieceEnergy (nativeOpeningWedge d)
      (fun p => ((lineDeriv ℝ F p (1,0):ℝ):ℂ))
      (fun p => ((lineDeriv ℝ F p (0,1):ℝ):ℂ)) =
        ∫⁻ p in openingRetainedWedge d,
          ENNReal.ofReal (wedgeGradientSquared d (logOpeningTrace f) p.2 p.1) := by
  let W := nativeOpeningWedge d
  let Ω := Prod.swap ⁻¹' openingRetainedWedge d
  let G (p : Plane) := wedgeInterpolation d (logOpeningTrace f) p.2 p.1
  have hΩ : IsOpen Ω := continuous_swap.isOpen_preimage _ (isOpen_openingRetainedWedge d)
  have hDirections (p : Plane) (v : Plane) :
      lineDeriv ℝ (G ∘ Prod.swap) p v = lineDeriv ℝ G p.swap v.swap := by
    unfold lineDeriv
    rfl
  calc
    _ = actualWeakPieceEnergy W (fun p => ((lineDeriv ℝ G (p.2,p.1) (0,1):ℝ):ℂ))
        (fun p => ((lineDeriv ℝ G (p.2,p.1) (1,0):ℝ):ℂ)) := by
      unfold actualWeakPieceEnergy
      apply setLIntegral_congr_fun (isOpen_nativeOpeningWedge d).measurableSet
      intro z hz
      have hp : (z.re,z.im) ∈ Ω := hz
      have he : F =ᶠ[𝓝 ((z.re,z.im):Plane)] (G ∘ Prod.swap) :=
        Filter.eventuallyEq_of_mem (hΩ.mem_nhds hp) hEq
      have hx : lineDeriv ℝ F (z.re,z.im) (1,0) = lineDeriv ℝ G (z.im,z.re) (0,1) :=
        (he.lineDeriv_eq (𝕜 := ℝ) (v := (1,0))).trans (hDirections _ _)
      have hy : lineDeriv ℝ F (z.re,z.im) (0,1) = lineDeriv ℝ G (z.im,z.re) (1,0) :=
        (he.lineDeriv_eq (𝕜 := ℝ) (v := (0,1))).trans (hDirections _ _)
      simp only [hx,hy]
    _ = _ := native_opening_wedge_energy_eq hd hDR hM

end WP.V5.CuspOpening
