import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalHardCuspRetained
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalMaassSelbergSharpTrace
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalMaassSelbergHighTail

/-! The squared sharp Eisenstein norm lost above the actual retained
height is controlled by the original zero-mode-free cusp tail. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

open Set MeasureTheory Function Metric
open scoped MatrixGroups UpperHalfPlane ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.AmbientSpectral WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm WP.V5.Stage1.RegularizedHeat.CuspAtlasCount
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open ActualOperator PartialSpectral

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local notation "D" => C.lift.group
local notation "A" => C.atlas
local notation "π" => OrbitSurface.projection D
local notation "Q" => ActualPDE.Surface D
local notation "μ" => ActualPDE.surfaceArea D

private def originalHighTail (Y : ℝ) (i : Fin C.atlas.count) : Set Q :=
  π '' ((fun z : ℍ => C.atlas.scaling i • z) '' horoballStrip 1 Y)

private theorem originalHighTail_eq_projected_horoball (Y : ℝ) (hY : 0 < Y) (i : Fin C.atlas.count) :
    originalHighTail C Y i=π '' ((fun z : ℍ => C.atlas.scaling i • z) '' {z : ℍ | Y < z.im}) := by
  let e := Real.arsinh (1/(2*Y))
  have he : 0<e := Real.arsinh_pos_iff.mpr (one_div_pos.mpr (mul_pos (by norm_num) hY))
  have hE : |(1:ℝ)|/(2*Real.sinh e)=Y := by
    dsimp [e]
    rw [abs_one,Real.sinh_arsinh]
    field_simp
  let a : primitiveParabolics D := ⟨C.atlas.generator i,generator_primitive D A i⟩
  have hf := generator_inFrame D A i
  have hEq := projection_image_cuspPeriodStrip D a.val (C.atlas.scaling i) 1 e one_ne_zero he hf
  rw [displacementRegion_horoball (C.atlas.scaling i) a.val 1 e he hf] at hEq
  unfold cuspPeriodStrip horoball at hEq
  rw [hE,abs_one] at hEq
  exact hEq

private theorem originalHighTail_measurable (Y : ℝ) (hY : 0<Y) (i : Fin C.atlas.count) :
    MeasurableSet (originalHighTail C Y i) := by
  rw [originalHighTail_eq_projected_horoball C Y hY i]
  exact ((OrbitSurface.isOpenQuotientMap_projection D).isOpenMap _
    ((Homeomorph.smul (C.atlas.scaling i) : ℍ ≃ₜ ℍ).isOpenMap _
      (isOpen_lt continuous_const UpperHalfPlane.continuous_im))).measurableSet

private theorem originalHighTail_pairwise (Y : ℝ) (hNative : ∀ i,C.atlas.height i≤Y) :
    Pairwise (Disjoint on originalHighTail C Y) := by
  intro i j hij
  apply (C.atlas.disjoint i j hij).mono <;>
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  · exact actual_cusp_point_mem_atlas_tail_of_height D A i z ((hNative i).trans_lt hz.2)
  · exact actual_cusp_point_mem_atlas_tail_of_height D A j z ((hNative j).trans_lt hz.2)

private theorem originalHighTail_mem_readout (Y : ℝ) (i : Fin C.atlas.count) (p : Q)
    (hp : p∈originalHighTail C Y i) :
    ∃ x∈Ico (0:ℝ) 1, ∃ y : {y : ℝ // 0<y}, Y<y.val ∧ p=Cusps.horocyclePoint D (C.atlas.scaling i) x y := by
  obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := hp
  let y : {y : ℝ // 0<y} := ⟨z.im,z.im_pos⟩
  have hZ : Cusps.upperPoint z.re y=z := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [Cusps.upperPoint,y,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
  refine ⟨z.re,hz.1,y,hz.2,?_⟩
  rw [Cusps.horocyclePoint,hZ]

/-- The exact retained spectral norm plus the true high-cusp discarded
norm is the full literal sharply truncated norm. -/
theorem original_retained_sharp_norm_partition
    (E : Fin C.atlas.count→ℂ→Q→ℂ) (j : Fin C.atlas.count) (s : ℂ) (Y : ℝ)
    (hE : MemLp (originalSharpEisenstein D A E j s Y) 2 μ) :
    (∫ p,‖originalSharpEisenstein D A E j s Y p‖^2 ∂μ) =
      (∫ p in retainedSourceCuspLocus C Y,‖E j s p‖^2 ∂μ)+
      ∫ p in (retainedSourceCuspLocus C Y)ᶜ,‖originalSharpEisenstein D A E j s Y p‖^2 ∂μ := by
  let K := retainedSourceCuspLocus C Y
  have hK : MeasurableSet K := (isOpen_compl_retainedSourceCuspLocus C Y).measurableSet.of_compl
  have hI := (memLp_two_iff_integrable_sq_norm (MemLp.aestronglyMeasurable hE)).mp hE
  have hR (p : Q) (hp : p∈K) : originalSharpEisenstein D A E j s Y p=E j s p := by
    simp [originalSharpEisenstein,original_retained_hard_wave_eq_zero C Y _ _ p hp]
  rw [←integral_add_compl hK hI, setIntegral_congr_fun hK (fun p hp => congrArg (fun z : ℂ => ‖z‖^2) (hR p hp))]

/-- The same sharp row on the higher cusp is bounded by its lower sharp
L² norm multiplied by the explicit original quadratic altitude ratio. -/
theorem exists_original_sharp_cusp_tail_transfer
    (hG : GraphSingleValued (closedDifferentialGraph D)) (hArea : μ univ≠⊤)
    (E : Fin C.atlas.count→ℂ→Q→ℂ) (hE : EisensteinIdentification D A E) :
    ∃ T₀ : ℝ, 1≤T₀ ∧ (∀ i,C.atlas.height i<T₀) ∧
      ∀ S ≥ T₀, ∀ Y ≥ S+2, ∀ r : ℝ, |r|≤S+2 → r≠0 → ∀ j,
        let s := (1/2:ℂ)+(r:ℂ)*Complex.I
        (∫ p in (retainedSourceCuspLocus C Y)ᶜ,‖originalSharpEisenstein D A E j s Y p‖^2 ∂μ)≤
          ((S+2)/Y)^2*(∫ p,‖originalSharpEisenstein D A E j s S p‖^2 ∂μ) := by
  classical
  obtain ⟨T,hT,hNative,hCut⟩ := exists_native_cutoff_zero_above_height_one_periods D A hE
  obtain ⟨B,hB,hBN,hSharp⟩ := exists_original_maass_selberg_sharp_trace D A hG hArea E hE
  let T₀ := max T B
  refine ⟨T₀,hT.trans (le_max_left _ _),fun i => (hNative i).trans_le (le_max_left _ _),?_⟩
  intro S hS Y hY r hR hr j s
  let Z := S+2
  have hSZ : S+1<Z := by dsimp [Z]; linarith
  have hSltZ : S<Z := (lt_add_one S).trans hSZ
  have hS₀ : 1≤S := (hT.trans (le_max_left _ _)).trans hS
  have hZ : 0<Z := by dsimp [Z]; linarith
  have hY₀ : 0<Y := hZ.trans_le hY
  have hS' : ∀ i,C.atlas.height i<S := fun i => (hNative i).trans_le ((le_max_left _ _).trans hS)
  have hY' : ∀ i,C.atlas.height i<Y := fun i => (hS' i).trans (hSltZ.trans_le hY)
  let W := max (S+2) (1/(2*Real.sinh (1/4))+1)
  have hW₁ : S+1≤W := hSZ.le.trans (le_max_left _ _)
  have hW : 0<W := hZ.trans_le (le_max_left _ _)
  have hDeep : 1/(2*Real.sinh (1/4))<W := (lt_add_one _).trans_le (le_max_right _ _)
  have hs : s.re=1/2 := by simp [s,Complex.add_re,Complex.mul_re]
  obtain ⟨ρ,G,F,U,hρ,_,hF,_,hGerm⟩ := exists_original_maass_selberg_regular_graph_germ
    D A hG hArea E hE j hS' hW₁ hW hDeep (hCut S ((le_max_left _ _).trans hS)) s hs
  obtain ⟨hGraph,hGraphEq,hU,hUR,hEU,hUMean⟩ := hGerm s (mem_ball_self hρ)
  let a := U s
  let b := originalSharpEisenstein D A E j s S
  let c := originalSharpEisenstein D A E j s Y
  let β (i : Fin C.atlas.count) := scatteringMatrix D A E s i j
  let energy := (1/4:ℝ)+r^2
  have hEnergy : s*(1-s)=(energy:ℂ) := by
    apply Complex.ext <;> norm_num [s,energy,pow_two,Complex.mul_re,Complex.mul_im] <;> ring
  have hMean (i : Fin C.atlas.count) (y : {y : ℝ // 0<y}) (hy : Z≤y.val) :
      (∫ x in Icc (0:ℝ) 1,a (Cusps.horocyclePoint D (C.atlas.scaling i) x y))=0 := by
    have hY' : C.atlas.height i<y.val := (hS' i).trans (hSltZ.trans_le hy)
    rw [hUMean i y hY']
    have hOne : Real.smoothTransition (y.val-S)=1 := Real.smoothTransition.one_of_one_le (by linarith [hSZ,hy])
    simp [hOne]
  let d := Real.log (Y/Z)
  have hd : 0≤d := Real.log_nonneg ((le_div_iff₀ hZ).mpr (by simpa using hY))
  have hExp : Z*Real.exp d=Y := by
    dsimp only [d]
    rw [Real.exp_log (div_pos hY₀ hZ)]
    field_simp [hZ.ne']
  have hPower : Real.exp (-2*d)=(Z/Y)^2 := by
    dsimp only [d]
    rw [show -2*Real.log (Y/Z)=-(Real.log (Y/Z)+Real.log (Y/Z)) by ring,
      Real.exp_neg,Real.exp_add,Real.exp_log (div_pos hY₀ hZ),pow_two]
    field_simp [hZ.ne',hY₀.ne']
  have hHigh : 1≤1/4-energy+4*Real.pi^2*Z^2 := by
    have hSq := (sq_le_sq₀ (abs_nonneg r) hZ.le).mpr hR
    rw [sq_abs] at hSq
    have hPi : 1≤Real.pi^2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have hZsq : 1≤Z^2 := one_le_pow₀ (by dsimp [Z]; linarith)
    dsimp only [energy]
    nlinarith only [hSq,hZsq,mul_le_mul_of_nonneg_right hPi (sq_nonneg Z)]
  have hAB (i : Fin C.atlas.count) (p : Q) (hp : p∈originalHighTail C Z i) : a p=b p := by
    obtain ⟨x,hx,y,hy,rfl⟩ := originalHighTail_mem_readout C Z i p hp
    let p := Cusps.horocyclePoint D (C.atlas.scaling i) x y
    have hY' : C.atlas.height i<y.val := (hS' i).trans (hSltZ.trans hy)
    have hSame (k : Fin C.atlas.count) (w : ℂ) :
        originalHardCuspWave D A k w S p=originalIncomingCuspWave D A k w S p := by
      dsimp only [p]
      rw [original_hard_cusp_wave_at_height D A i k w (hS' k) x hx y hY',
        original_incoming_cusp_wave_deep D A i k w (hS' k) x hx y hY' (hSZ.trans hy).le]
      simp [originalHardCuspProfile,(lt_add_one S).trans (hSZ.trans hy)]
    change a p=b p
    unfold b originalSharpEisenstein
    rw [hEU]
    simp_rw [hSame]
    ring
  have hBC (i : Fin C.atlas.count) (p : Q) (hp : p∈originalHighTail C Y i) : b p=c p := by
    obtain ⟨x,hx,y,hy,rfl⟩ := originalHighTail_mem_readout C Y i p hp
    exact original_hard_cut_eisenstein_equal_on_high_period C E j i s hS' hY' x hx y
      (hSltZ.trans (hY.trans_lt hy)) hy
  have hSub (i : Fin C.atlas.count) : originalHighTail C Y i⊆originalHighTail C Z i :=
    image_mono (image_mono (fun z hz => ⟨hz.1,hY.trans_lt hz.2⟩))
  have hL (i : Fin C.atlas.count) : (∫ p in originalHighTail C Y i,‖c p‖^2 ∂μ)≤
      ((Z/Y)^2)*(∫ p in originalHighTail C Z i,‖b p‖^2 ∂μ) := by
    have h := original_forced_cusp_column_high_tail_mass D A hG s energy hEnergy β i j hS' hZ hSZ F
      (fun i z => (hF i z).2) (G s).1 a hU hUR
      (by rwa [←hGraphEq]) (hMean i) hHigh d hd
    rw [hExp,hPower] at h
    rw [←setIntegral_congr_fun (originalHighTail_measurable C Y hY₀ i)
      (fun p hp => congrArg (fun z : ℂ => ‖z‖^2) ((hAB i p (hSub i hp)).trans (hBC i p hp))),
      ←setIntegral_congr_fun (originalHighTail_measurable C Z hZ i)
        (fun p hp => congrArg (fun z : ℂ => ‖z‖^2) (hAB i p hp))]
    exact h
  have hbL : MemLp b 2 μ := (hSharp S ((le_max_right _ _).trans hS) r hr).1 j
  have hcL : MemLp c 2 μ := (hSharp Y (((le_max_right _ _).trans hS).trans (hSltZ.trans_le hY).le) r hr).1 j
  have hbI := (memLp_two_iff_integrable_sq_norm (MemLp.aestronglyMeasurable hbL)).mp hbL
  have hcI := (memLp_two_iff_integrable_sq_norm (MemLp.aestronglyMeasurable hcL)).mp hcL
  have hUnion : (retainedSourceCuspLocus C Y)ᶜ=⋃ i,originalHighTail C Y i := by
    unfold retainedSourceCuspLocus
    rw [compl_compl]
    exact congrArg _ (funext fun i => (originalHighTail_eq_projected_horoball C Y hY₀ i).symm)
  rw [hUnion,integral_iUnion_fintype (originalHighTail_measurable C Y hY₀)
    (originalHighTail_pairwise C Y (fun i => (hY' i).le)) (fun i => hcI.integrableOn)]
  refine (Finset.sum_le_sum fun i _ => hL i).trans ?_
  rw [←Finset.mul_sum,←integral_iUnion_fintype (originalHighTail_measurable C Z hZ)
    (originalHighTail_pairwise C Z (fun i => ((hS' i).trans hSltZ).le)) (fun i => hbI.integrableOn)]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hbI (ae_of_all _ fun p => sq_nonneg _))
    (sq_nonneg _)

end WP.V5.Stage1.RegularizedHeat
