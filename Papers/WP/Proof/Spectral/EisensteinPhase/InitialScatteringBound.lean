import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialConstantTerm
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.DeepCuspFrames
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.CuspAtlasCount
import Papers.WP.Proof.Geometry.UnitCuspGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The actual width-one frames bound every nonexceptional initial height
by one at the physical height-one period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

open Filter Set MeasureTheory
open scoped Topology MatrixGroups UpperHalfPlane BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCollar
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm WP.V5.Stage1.RegularizedHeat.CuspAtlasCount
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (i j : Fin C.count)

omit [IsCancelSMul Γ ℍ] in
private theorem original_unit_cross_frame_entry_bound (d : Γ)
    (h0 : cuspFrameBetween Γ C i j d 1 0≠0) : 1≤|cuspFrameBetween Γ C i j d 1 0| := by
  let p := C.scaling i
  let q := C.scaling j
  let M := cuspFrameBetween Γ C i j d
  let b : Γ := d*(C.generator i)*d⁻¹
  let : DiscreteTopology (conjugatedGroup Γ q) := conjugatedGroup_discrete Γ q
  have hb : inFrame q b=M*(inFrame p (C.generator i))*M⁻¹ := by
    simp only [b,M,cuspFrameBetween,inFrame,Subgroup.coe_mul,Subgroup.coe_inv,p,q]
    group
  have hForm : inFrame p (C.generator i) = unipotent 1 ∨ inFrame p (C.generator i) = -unipotent 1 :=
    generator_inFrame Γ C i
  obtain ⟨h₀,h₁,h₂,h₃⟩ := signed_unit_entries _ hForm
  have he : inFrame q b 1 0 = -(inFrame p (C.generator i)) 0 0*(M 1 0)^2 := by
    rw [hb]
    exact (signed_unit_conjugate_entries _ _ _ rfl h₁ h₂ h₃).2.2.1
  have hNe : inFrame q b 1 0≠0 := by
    rw [he]
    have hA : (inFrame p (C.generator i)) 0 0≠0 := by intro h; simp [h] at h₀
    exact mul_ne_zero (neg_ne_zero.mpr hA) (pow_ne_zero 2 h0)
  have hBound := (signed_unit_shimizu (conjugatedGroup Γ q) _ _
    (inFrame_mem Γ q (C.generator j) (C.generator j).property)
    (inFrame_mem Γ q b b.property) (generator_inFrame Γ C j)).resolve_left hNe
  rw [he,abs_mul,abs_neg,h₀,one_mul,abs_pow] at hBound
  by_contra! h
  change |M 1 0|<1 at h
  nlinarith [abs_nonneg (M 1 0)]

private theorem original_ordinary_height_one_bound
    (x : ℝ) (a : OrdinaryCuspCoset Γ C i j) :
    cuspCosetHeight Γ C j a.val (C.scaling i • Cusps.upperPoint x ⟨1,by norm_num⟩)≤1 := by
  let z := Cusps.upperPoint x ⟨1,by norm_num⟩
  let M := cuspFrameBetween Γ C i j a.val.out
  let g := Matrix.SpecialLinearGroup.mapGL ℝ M
  have hM := original_unit_cross_frame_entry_bound Γ C i j a.val.out
    ((cusp_coset_lower_left_nonzero_iff Γ C i j a.val).mpr a.property)
  have hz : z.im=1 := by simp [z,Cusps.upperPoint]
  have hEq : cuspCosetHeight Γ C j a.val (C.scaling i • z) = (g • z).im := by
    change ((C.scaling j)⁻¹ • (a.val.out : SL(2,ℝ)) • (C.scaling i • z)).im = (M • z).im
    simp only [M,cuspFrameBetween,mul_smul]
  rw [hEq,UpperHalfPlane.im_smul_eq_div_normSq]
  change |M.val.det| * z.im/Complex.normSq (UpperHalfPlane.denom g z)≤1
  rw [M.property,abs_one,hz,one_mul]
  have hDen := Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero g z)
  apply (div_le_iff₀ hDen).mpr
  rw [one_mul]
  have hSq : (1:ℝ)≤(M 1 0)^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hM 2
    simpa only [one_pow,sq_abs] using h
  change 1≤Complex.normSq ((M 1 0:ℂ)*(z:ℂ)+M 1 1)
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,UpperHalfPlane.coe_im,hz,mul_one]
  nlinarith [sq_nonneg (M 1 0*z.re+M 1 1)]

/-- The literal original height-one scattering entries are uniformly
bounded in the initial region `2 ≤ Re(s)` by their positive value at two. -/
theorem original_initial_scattering_norm_le_at_two
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hE : EisensteinIdentification Γ C E) (s : ℂ) (hs : (2:ℝ) ≤ Complex.re s) :
    ‖scatteringMatrix Γ C E s i j‖ ≤ ‖scatteringMatrix Γ C E 2 i j‖ := by
  let U := Icc (0:ℝ) 1
  let y : {a : ℝ // 0<a} := ⟨1,by norm_num⟩
  let V (a : ℂ) (q : CuspCosets Γ C j) (t : ℝ) := initialEisensteinTerm Γ C j a
    (C.scaling i • Cusps.upperPoint t y) q
  let f (a : ℂ) (q : OrdinaryCuspCoset Γ C i j) := ∫ t in U,V a q.val t
  have hS₀ (a : ℂ) (ha : 1<a.re) := initial_eisenstein_horocycle_integral_hasSum Γ C E hE i j a ha y
  have hf (a : ℂ) (ha : 1<a.re) : Summable (f a) := (hS₀ a ha).summable.subtype _
  have hSum (a : ℂ) (ha : 1<a.re) : scatteringMatrix Γ C E a i j=∑' q,f a q := by
    let g (q : CuspCosets Γ C j) := ∫ t in U,V a q t
    have hS : HasSum g (∫ t in U,E j a (Cusps.horocyclePoint Γ (C.scaling i) t y)) := hS₀ a ha
    have hD : (∑' q : {q : CuspCosets Γ C j // IsDiagonalCuspCoset Γ C i j q},g q.val)=
        if i=j then 1 else 0 := by
      by_cases hij : i=j
      · subst i
        let q : {q : CuspCosets Γ C j // IsDiagonalCuspCoset Γ C j j q} :=
          ⟨leftPeripheralCoset Γ C j 1,rfl,rfl⟩
        rw [tsum_eq_single q (fun p hp => (hp (Subtype.ext p.property.2)).elim),ite_eq_left rfl]
        have hPoint (t : ℝ) : V a q.val t=1 := by
          unfold V q y
          rw [initial_eisenstein_term_of_left_peripheral_representative Γ C j]
          simp [Cusps.upperPoint]
        simp [g,hPoint,U]
      · let : IsEmpty {q : CuspCosets Γ C j // IsDiagonalCuspCoset Γ C i j q} := ⟨fun q => hij q.property.1⟩
        simp [hij]
    unfold scatteringMatrix
    change (∫ t in U,E j a (Cusps.horocyclePoint Γ (C.scaling i) t y))-(if i=j then 1 else 0)=_
    rw [←hS.tsum_eq,←hS.summable.tsum_subtype_add_tsum_subtype_compl
      {q : CuspCosets Γ C j | IsDiagonalCuspCoset Γ C i j q}]
    change (∑' q : {q : CuspCosets Γ C j // IsDiagonalCuspCoset Γ C i j q},g q.val) +
      (∑' q,f a q) - (if i=j then 1 else 0)=_
    rw [hD,add_sub_cancel_left]
  have hTwo : 1<Complex.re (2:ℂ) := by norm_num
  have hRight : 1<s.re := lt_of_lt_of_le (by norm_num : (1:ℝ)<2) hs
  have hCmp (q : OrdinaryCuspCoset Γ C i j) : ‖f s q‖≤‖f 2 q‖ := by
    have hH (t : ℝ) : 0<cuspCosetHeight Γ C j q.val (C.scaling i • Cusps.upperPoint t y) :=
      ((C.scaling j)⁻¹ • ((q.val.out : Γ) : SL(2,ℝ)) •
        (C.scaling i • Cusps.upperPoint t y)).im_pos
    have hV (a : ℂ) (t : ℝ) : V a q.val t =
        (cuspCosetHeight Γ C j q.val (C.scaling i • Cusps.upperPoint t y):ℂ)^a := rfl
    have hCont (a : ℂ) : Continuous (fun t => V a q.val t) := by
      have hH' : Continuous (fun t => cuspCosetHeight Γ C j q.val (C.scaling i • Cusps.upperPoint t y)) := by
        apply UpperHalfPlane.continuous_im.comp
        apply (isometry_smul ℍ _).continuous.comp
        apply (isometry_smul ℍ _).continuous.comp
        apply (isometry_smul ℍ _).continuous.comp
        apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
        exact Complex.continuous_ofReal.add continuous_const
      simp_rw [hV]
      exact continuous_iff_continuousAt.mpr fun t =>
        (continuousAt_cpow_const (Or.inl (by simpa using hH t))).comp
          (Complex.continuous_ofReal.comp hH').continuousAt
    have hPt (t : ℝ) : ‖V s q.val t‖≤‖V 2 q.val t‖ := by
      rw [hV,hV,Complex.norm_cpow_eq_rpow_re_of_pos (hH t),
        Complex.norm_cpow_eq_rpow_re_of_pos (hH t)]
      exact Real.rpow_le_rpow_of_exponent_ge (hH t)
        (original_ordinary_height_one_bound Γ C i j t q) (show Complex.re (2:ℂ) ≤ s.re by simpa using hs)
    have hCast (t : ℝ) : (‖V 2 q.val t‖:ℂ)=V 2 q.val t := by
      rw [hV,Complex.norm_cpow_eq_rpow_re_of_pos (hH t)]
      rw [Complex.cpow_ofNat,←Complex.ofReal_pow,show Complex.re (2:ℂ) = 2 by norm_num,Real.rpow_two]
    calc
      _ ≤ ∫ t in U,‖V s q.val t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in U,‖V 2 q.val t‖ := integral_mono_of_nonneg
        (Eventually.of_forall fun _ => norm_nonneg _) ((hCont 2).norm.continuousOn.integrableOn_Icc)
        (Eventually.of_forall hPt)
      _ = _ := by
        have he : ((∫ t in U,‖V 2 q.val t‖ : ℝ):ℂ)=f 2 q := by
          rw [←integral_complex_ofReal]
          exact integral_congr_ae (Eventually.of_forall hCast)
        rw [←he,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  rw [hSum s hRight,hSum 2 hTwo]
  have hTerm (q : OrdinaryCuspCoset Γ C i j) : ((‖f 2 q‖:ℝ):ℂ)=f 2 q := by
    let a (t : ℝ) := cuspCosetHeight Γ C j q.val (C.scaling i • Cusps.upperPoint t y)
    have he : ((∫ t in U,(a t)^2 : ℝ):ℂ)=f 2 q := by
      rw [←integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with t
      change (((a t)^2:ℝ):ℂ)=(a t:ℂ)^(2:ℂ)
      rw [Complex.cpow_ofNat,Complex.ofReal_pow]
    rw [←he,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  calc
    _ ≤ ∑' q,‖f s q‖ := norm_tsum_le_tsum_norm (hf s hRight).norm
    _ ≤ ∑' q,‖f 2 q‖ := (hf s hRight).norm.tsum_le_tsum hCmp (hf 2 hTwo).norm
    _ = _ := by
      have he : ((∑' q,‖f 2 q‖ : ℝ):ℂ)=∑' q,f 2 q := by
        rw [Complex.ofReal_tsum]
        exact tsum_congr hTerm
      rw [←he,Complex.norm_real,Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]

#print axioms original_initial_scattering_norm_le_at_two

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
