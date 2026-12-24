import Papers.WP.Proof.Spectral.RegularizedHeatSource.FullWpHeatL1
import Papers.WP.Proof.Spectral.Huang.AllGenusShortCurveMean.Classes
import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.PrimitiveHeatInversePeriod

/-! Small-time orbital heat estimates on the original oriented source.
The count comparison uses its exactly equivalent unoriented catalogue. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External WP.Probability
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.CuspUniform
open WP.V5.Spectral.InverseShort WP.V5.Spectral.AllGenusShort
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.RegularizedGeometric SimpleHeat
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.OrbitalGaussian
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal BigOperators

private def realOrbitalHeatTerm (t ell : ℝ) (m : ℕ) : ℝ :=
  ell / Real.sinh (((m:ℝ)+1)*ell/2) *
    (Real.exp (-t/4-(((m:ℝ)+1)*ell)^2/(4*t)) / Real.sqrt (4*Real.pi*t))

private theorem realOrbitalHeatTerm_nonneg {t ell : ℝ} (ht : 0<t) (hℓ : 0<ell) (m : ℕ) :
    0 ≤ realOrbitalHeatTerm t ell m := by
  unfold realOrbitalHeatTerm
  positivity [Real.sinh_pos_iff.mpr (show 0<((m:ℝ)+1)*ell/2 by positivity)]

private theorem geodesicHeatKernel_real {t : ℝ} (ht : 0<t) (u : ℝ) :
    geodesicHeatKernel (t:ℂ) u =
      ((Real.exp (-t/4-u^2/(4*t))/Real.sqrt (4*Real.pi*t):ℝ):ℂ) := by
  have hS : Complex.sqrt ((4*Real.pi*t:ℝ):ℂ) = (Real.sqrt (4*Real.pi*t):ℂ) := by
    rw [Complex.sqrt,Real.sqrt_eq_rpow]
    rw [show (2:ℂ)⁻¹ = ((1/2:ℝ):ℂ) by norm_num]
    exact (Complex.ofReal_cpow (by positivity : 0≤4*Real.pi*t) (1/2:ℝ)).symm
  unfold geodesicHeatKernel
  push_cast at hS ⊢
  rw [hS]

/-- At a positive real heat time the actual complex kernel uses the
positive principal square root with the unshifted Gaussian normalization. -/
theorem geodesic_heat_kernel_of_real {t : ℝ} (ht : 0<t) (u : ℝ) :
    geodesicHeatKernel (t:ℂ) u =
      ((Real.exp (-t/4-u^2/(4*t))/Real.sqrt (4*Real.pi*t):ℝ):ℂ) :=
  geodesicHeatKernel_real ht u

private theorem realOrbitalHeatTerm_cast {t ell : ℝ} (ht : 0<t) (m : ℕ) :
    cutoffHeatRepetition ell (fun _=>0) (t:ℂ) m = (realOrbitalHeatTerm t ell m:ℂ) := by
  rw [cutoffHeatRepetition,geodesicHeatKernel_real ht]
  unfold realOrbitalHeatTerm
  push_cast
  simp only [sub_zero,mul_one]
  ring

private theorem realOrbitalHeatTerm_gaussian_inverse {t ell : ℝ} (ht : 0<t) (hℓ : 0<ell) :
    Summable (realOrbitalHeatTerm t ell) ∧
      (∑' m, realOrbitalHeatTerm t ell m) ≤ 2*Real.exp (-ell^2/(8*t))/ell := by
  let c := 1/(8*t)
  let C := 1/Real.sqrt (4*Real.pi*t)
  let u (m : ℕ) := ((m:ℝ)+1)*ell
  have hc : 0<c := by dsimp [c]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have hK (v : ℝ) : ‖geodesicHeatKernel (t:ℂ) v‖ ≤ C*Real.exp (-(2*c)*v^2) := by
    rw [geodesicHeatKernel_real ht,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    dsimp [C]
    rw [one_div,mul_comm (Real.sqrt (4*Real.pi*t))⁻¹,←div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    dsimp [c]
    have h : -(2*(1/(8*t)))*v^2 = -(v^2/(4*t)) := by ring
    rw [h,neg_div]
    exact sub_le_iff_le_add.mpr (by linarith)
  have hTerm (m : ℕ) : realOrbitalHeatTerm t ell m ≤
      (2*C*Real.exp (-c*ell^2)/ell)*(ell*Real.exp (-c*(u m)^2)) := by
    have hm := HeatExpectation.full_repetition_norm_bound ell C (2*c) hℓ hC (t:ℂ) hK m
    rw [realOrbitalHeatTerm_cast ht,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (realOrbitalHeatTerm_nonneg ht hℓ m)] at hm
    have hu : ell≤u m := by dsimp [u]; nlinarith [Nat.cast_nonneg (α:=ℝ) m]
    have hsq : ell^2≤(u m)^2 := (sq_le_sq₀ hℓ.le (hℓ.le.trans hu)).mpr hu
    refine hm.trans ?_
    calc
      _ ≤ (2*C/ell)*(ell*Real.exp ((-c*ell^2)+(-c*(u m)^2))) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]
      _ = _ := by rw [Real.exp_add]; ring
  obtain ⟨hG,hSum⟩ := gaussian_period_sampling c ell hc hℓ
  let a := 2*C*Real.exp (-c*ell^2)/ell
  have hGS : Summable (fun m => a*(ell*Real.exp (-c*(u m)^2))) := hG.mul_left a
  have hS := hGS.of_nonneg_of_le (fun m => realOrbitalHeatTerm_nonneg ht hℓ m) hTerm
  refine ⟨hS,?_⟩
  have hComp : C*Real.sqrt (Real.pi/c) ≤ 2 := by
    dsimp [C]
    rw [one_div,mul_comm,←div_eq_mul_inv]
    have hD : 0<Real.sqrt (4*Real.pi*t) := Real.sqrt_pos.mpr (by positivity)
    apply (div_le_iff₀ hD).mpr
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    dsimp [c]
    rw [div_div_eq_mul_div,div_one]
    nlinarith [mul_nonneg Real.pi_pos.le ht.le]
  calc
    _ ≤ ∑' m, a*(ell*Real.exp (-c*(u m)^2)) := hS.tsum_le_tsum hTerm hGS
    _ = a*(∑' m, ell*Real.exp (-c*(u m)^2)) := tsum_mul_left
    _ ≤ a*(Real.sqrt (Real.pi/c)/2) := mul_le_mul_of_nonneg_left hSum (by dsimp [a]; positivity)
    _ = (C*Real.sqrt (Real.pi/c))*Real.exp (-c*ell^2)/ell := by dsimp [a]; ring
    _ ≤ 2*Real.exp (-c*ell^2)/ell := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hComp (by positivity)) hℓ.le
    _ = _ := by dsimp [c]; ring

private theorem realOrbitalHeatTerm_long {t ell d : ℝ} (ht : 0<t) (ht1 : t≤1)
    (hℓ : 0<ell) (hd : 0<d) (m : ℕ) (hLd : d≤((m:ℝ)+1)*ell) :
    realOrbitalHeatTerm t ell m ≤
      ((4/d^2)*Real.exp (1/4+d^2/4))*Real.sqrt t*realOrbitalHeatTerm 1 ell m := by
  let u := ((m:ℝ)+1)*ell
  have hu : 0<u := by dsimp [u]; positivity
  have hd2 : d^2≤u^2 := (sq_le_sq₀ hd.le hu.le).mpr hLd
  have hc : 0≤1/(4*t)-1/4 := by
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1)
      (show 0<4*t by positivity) (show 4*t≤4 by linarith))
  have hCase : -t/4-u^2/(4*t) ≤ (1/4+d^2/4)+(-d^2/(4*t))+(-1/4-u^2/4) := by
    have h := mul_le_mul_of_nonneg_right hd2 hc
    have hA : -t/4-u^2*(1/(4*t)) ≤
        (1/4+d^2/4)+(-d^2*(1/(4*t)))+(-1/4-u^2/4) := by
      rw [mul_sub,mul_sub] at h
      linarith
    convert hA using 1 <;> ring
  have hdT : 0<d^2/(4*t) := by positivity
  have hTail : Real.exp (-d^2/(4*t)) ≤ 4*t/d^2 := by
    rw [neg_div,Real.exp_neg]
    calc
      _ ≤ (d^2/(4*t))⁻¹ := inv_anti₀ hdT (by linarith [Real.add_one_le_exp (d^2/(4*t))])
      _ = _ := by rw [inv_div]
  have hGaussian : Real.exp (-t/4-u^2/(4*t)) ≤
      Real.exp (1/4+d^2/4)*(4*t/d^2)*Real.exp (-1/4-u^2/4) := by
    refine (Real.exp_le_exp.mpr hCase).trans ?_
    have he : Real.exp ((1/4+d^2/4)+(-d^2/(4*t))+(-1/4-u^2/4)) =
        Real.exp (1/4+d^2/4)*Real.exp (-d^2/(4*t))*Real.exp (-1/4-u^2/4) := by
      rw [Real.exp_add,Real.exp_add]
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTail (by positivity)) (by positivity)
  have hRoot : Real.sqrt (4*Real.pi*t) = Real.sqrt (4*Real.pi)*Real.sqrt t :=
    Real.sqrt_mul (by positivity) t
  have hsT : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hWeight : 0≤ell/Real.sinh (u/2) := by
    positivity [Real.sinh_pos_iff.mpr (show 0<u/2 by positivity)]
  calc
    realOrbitalHeatTerm t ell m =
        ell/Real.sinh (u/2)*(Real.exp (-t/4-u^2/(4*t))/Real.sqrt (4*Real.pi*t)) := rfl
    _ ≤ ell/Real.sinh (u/2)*
        ((Real.exp (1/4+d^2/4)*(4*t/d^2)*Real.exp (-1/4-u^2/4))/Real.sqrt (4*Real.pi*t)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hGaussian (Real.sqrt_nonneg _)) hWeight
    _ = _ := by
      unfold realOrbitalHeatTerm
      simp only [mul_one]
      change _ = ((4/d^2)*Real.exp (1/4+d^2/4))*Real.sqrt t *
        (ell/Real.sinh (u/2)*(Real.exp (-1/4-u^2/4)/Real.sqrt (4*Real.pi)))
      rw [hRoot]
      field_simp
      nlinarith [Real.sq_sqrt ht.le]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W : ClassicalWPSource SB)

private theorem actual_unoriented_real_orbital {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (t : ℝ) (ht : 0<t) :
    let Γ := (sourceLift W g n hs X).group
    Summable (fun p : Classes.Primitive Γ × ℕ => realOrbitalHeatTerm t (Classes.length Γ p.1) p.2) ∧
    actualWpFullHeatOrbital W X (t:ℂ) =
      ((∑' p : Classes.Primitive Γ × ℕ, realOrbitalHeatTerm t (Classes.length Γ p.1) p.2):ℝ) := by
  let Γ := (sourceLift W g n hs X).group
  let f (p : Classes.Primitive Γ × ℕ) := realOrbitalHeatTerm t (Classes.length Γ p.1) p.2
  have hSumm := full_orbital_heat_summable Γ (source_actual_area_finite W hs X) (t:ℂ)
    (by simpa only [Complex.ofReal_re] using ht)
  simp_rw [realOrbitalHeatTerm_cast ht] at hSumm
  have hS : Summable f := Complex.summable_ofReal.mp hSumm
  refine ⟨hS,?_⟩
  rw [actualWpFullHeatOrbital,dite_eq_left hs,actualHeatOrbitalTail]
  simp_rw [realOrbitalHeatTerm_cast ht]
  change (∑' p, Complex.ofReal (f p)) = Complex.ofReal (∑' p,f p)
  exact (Complex.ofRealCLM.map_tsum hS).symm

/-- For positive real times the genuine oriented orbital heat is
nonnegative. The scalar absolute sum retains both orientations. -/
theorem actual_wp_full_heat_orbital_real_nonnegative {g n : ℕ}
    (X : G.Moduli g n (fun _=>0)) (t : ℝ) (ht : 0<t) :
    (actualWpFullHeatOrbital W X (t:ℂ)).im=0 ∧
      0≤(actualWpFullHeatOrbital W X (t:ℂ)).re := by
  by_cases hs : WP.Stable g n
  · rw [(actual_unoriented_real_orbital W hs X t ht).2]
    refine ⟨Complex.ofReal_im _,?_⟩
    rw [Complex.ofReal_re]
    exact tsum_nonneg fun p => realOrbitalHeatTerm_nonneg ht (Classes.length_pos _ p.1) p.2
  · simp [actualWpFullHeatOrbital,hs]


/-- At any fixed positive time, every primitive in a fixed positive length
window gives a common strictly positive contribution from its first repeat. -/
theorem actual_wp_real_heat_finset_first_repetition_bound (t a b : ℝ) (ht : 0<t) (ha : 0<a) (hab : a≤b) :
    ∃ c : ℝ, 0<c ∧ ∀ {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0)),
      let Γ := (sourceLift W g n hs X).group
      ∀ F : Finset (Classes.Primitive Γ),
        (∀ γ ∈ F, Classes.length Γ γ ∈ Icc a b) →
        c*(F.card:ℝ) ≤ (actualWpFullHeatOrbital W X (t:ℂ)).re := by
  let c := (a/Real.sinh (b/2))*(Real.exp (-t/4-b^2/(4*t))/Real.sqrt (4*Real.pi*t))
  have hb : 0<b := ha.trans_le hab
  have hsb : 0<Real.sinh (b/2) := Real.sinh_pos_iff.mpr (half_pos hb)
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  intro g n hs X Γ F hF
  let L := Classes.length Γ
  let f (p : Classes.Primitive Γ × ℕ) := realOrbitalHeatTerm t (L p.1) p.2
  let E : Classes.Primitive Γ ↪ Classes.Primitive Γ × ℕ := ⟨fun γ => (γ,0),fun _ _ h => congrArg Prod.fst h⟩
  have hSingle (γ : Classes.Primitive Γ) (hγ : γ ∈ F) : c ≤ f (E γ) := by
    have hℓ : 0<L γ := Classes.length_pos Γ γ
    have hsℓ : 0<Real.sinh (L γ/2) := Real.sinh_pos_iff.mpr (half_pos hℓ)
    have h := hF γ hγ
    change a≤L γ ∧ L γ≤b at h
    have hDen := Real.sinh_le_sinh.mpr (div_le_div_of_nonneg_right h.2 (by norm_num : (0:ℝ)≤2))
    have hW : a/Real.sinh (b/2) ≤ L γ/Real.sinh (L γ/2) :=
      (div_le_div_of_nonneg_left ha.le hsℓ hDen).trans (div_le_div_of_nonneg_right h.1 hsℓ.le)
    have hGauss : Real.exp (-t/4-b^2/(4*t)) ≤ Real.exp (-t/4-(L γ)^2/(4*t)) := by
      apply Real.exp_le_exp.mpr
      have h := div_le_div_of_nonneg_right ((sq_le_sq₀ hℓ.le hb.le).mpr h.2) (show 0≤4*t by positivity)
      linarith
    change c≤realOrbitalHeatTerm t (L γ) 0
    unfold c realOrbitalHeatTerm
    simp only [Nat.cast_zero,zero_add,one_mul]
    exact mul_le_mul hW (div_le_div_of_nonneg_right hGauss (Real.sqrt_nonneg _)) (by positivity) (by positivity)
  obtain ⟨hS,hQ⟩ := actual_unoriented_real_orbital W hs X t ht
  rw [hQ,Complex.ofReal_re]
  calc
    _ = ∑ γ ∈ F,c := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
    _ ≤ ∑ γ ∈ F,f (E γ) := Finset.sum_le_sum (fun γ hγ => hSingle γ hγ)
    _ = ∑ p ∈ F.map E,f p := by rw [Finset.sum_map]
    _ ≤ ∑' p,f p := hS.sum_le_tsum _ (fun p _ => realOrbitalHeatTerm_nonneg ht (Classes.length_pos Γ p.1) p.2)

/-- A shell upper length for the Gaussian stage j, clipped inside the
physical short-curve range where the native inverse moment is available. -/
def shortGaussianRadius (t d : ℝ) (j : ℕ) : ℝ :=
  min d (Real.sqrt (8*t*((j:ℝ)+1)))

private def shortGaussianEnvelope (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ≠⊤) (t d : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal (2*Real.exp (-(j:ℝ))*shortInverseClassSum Γ hf (shortGaussianRadius t d j))

private theorem shortGaussianEnvelope_majorizes (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ≠⊤) (t d : ℝ) (ht : 0<t) :
    ENNReal.ofReal (∑ γ ∈ ActualSurface.shortClassesOfFiniteArea Γ hf d,
      2*Real.exp (-(Classes.length Γ γ)^2/(8*t))/Classes.length Γ γ) ≤
      shortGaussianEnvelope Γ hf t d := by
  classical
  let C := ActualSurface.shortClassesOfFiniteArea Γ hf d
  let L := Classes.length Γ
  let j (γ : Classes.Primitive Γ) := Nat.floor ((L γ)^2/(8*t))
  let w (j : ℕ) := 2*Real.exp (-(j:ℝ))
  let b (γ : Classes.Primitive Γ) := 2*Real.exp (-(L γ)^2/(8*t))/L γ
  have hz : ∀ j : ℕ, 0≤w j := fun _ => by dsimp [w]; positivity
  have hc (γ : Classes.Primitive Γ) : 0≤b γ := by dsimp [b,L]; positivity [Classes.length_pos Γ γ]
  have hSum (k : ℕ) : (∑ γ ∈ C.filter (fun γ => j γ=k), b γ) ≤
      w k*shortInverseClassSum Γ hf (shortGaussianRadius t d k) := by
    have hr (γ : Classes.Primitive Γ) (hγ : γ ∈ C.filter (fun γ => j γ=k)) :
        L γ ≤ shortGaussianRadius t d k := by
      have hF := Finset.mem_filter.mp hγ
      have hL : L γ ≤ d := (ActualSurface.mem_shortClassesOfFiniteArea Γ hf d γ).mp hF.1
      have hq : (L γ)^2/(8*t) < (k:ℝ)+1 := by
        rw [←hF.2]
        exact Nat.lt_floor_add_one _
      have hs : (L γ)^2 ≤ 8*t*((k:ℝ)+1) := by
        have h := (div_lt_iff₀ (show 0<8*t by positivity)).mp hq
        nlinarith
      refine le_min hL ?_
      exact (Real.le_sqrt (Classes.length_pos Γ γ).le (by positivity)).2 hs
    have hsub : C.filter (fun γ => j γ=k) ⊆
        ActualSurface.shortClassesOfFiniteArea Γ hf (shortGaussianRadius t d k) :=
      fun γ hγ => (ActualSurface.mem_shortClassesOfFiniteArea Γ hf _ γ).mpr (hr γ hγ)
    calc
      _ ≤ ∑ γ ∈ C.filter (fun γ => j γ=k), w k*(1/L γ) := by
        apply Finset.sum_le_sum
        intro γ hγ
        have hl := Classes.length_pos Γ γ
        have hF := (Finset.mem_filter.mp hγ).2
        have hq : (k:ℝ)≤(L γ)^2/(8*t) := by
          rw [←hF]
          exact Nat.floor_le (by positivity)
        unfold b w
        rw [mul_one_div]
        apply div_le_div_of_nonneg_right _ hl.le
        have hle : -(L γ)^2/(8*t) ≤ -(k:ℝ) := by rw [neg_div]; linarith
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by norm_num)
      _ ≤ ∑ γ ∈ ActualSurface.shortClassesOfFiniteArea Γ hf (shortGaussianRadius t d k), w k*(1/L γ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun γ _ _=>by positivity [Classes.length_pos Γ γ,hz k])
      _ = _ := by unfold shortInverseClassSum; rw [Finset.mul_sum]
  change ENNReal.ofReal (∑ γ ∈ C,b γ) ≤ _
  rw [←Finset.sum_fiberwise_of_maps_to (fun γ hγ => Finset.mem_image_of_mem j hγ) b,
    ENNReal.ofReal_sum_of_nonneg (fun k _ => Finset.sum_nonneg (fun γ _=>hc γ))]
  exact (Finset.sum_le_sum (fun k _ => ENNReal.ofReal_le_ofReal (hSum k))).trans (ENNReal.sum_le_tsum _)

private theorem actual_wp_small_time_primitive_bound {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (t d : ℝ) (ht : 0<t) (ht1 : t≤1) (hd : 0<d) :
    let Γ := (sourceLift W g n hs X).group
    let B := shortGaussianEnvelope Γ (source_actual_area_finite W hs X) t d
    let C := (4/d^2)*Real.exp (1/4+d^2/4)
    ENNReal.ofReal ((actualWpFullHeatOrbital W X (t:ℂ)).re) ≤
      B + ENNReal.ofReal (C*Real.sqrt t*(actualWpFullHeatOrbital W X 1).re) := by
  classical
  let Γ := (sourceLift W g n hs X).group
  let hf := source_actual_area_finite W hs X
  let short := ActualSurface.shortClassesOfFiniteArea Γ hf d
  let C := (4/d^2)*Real.exp (1/4+d^2/4)
  let L := Classes.length Γ
  let R (s : ℝ) (γ : Classes.Primitive Γ) := ∑' m, realOrbitalHeatTerm s (L γ) m
  let b (γ : Classes.Primitive Γ) := if γ ∈ short then 2*Real.exp (-(L γ)^2/(8*t))/L γ else 0
  have hS (s : ℝ) (hs : 0<s) : Summable (R s) :=
    ((actual_unoriented_real_orbital W ‹WP.Stable g n› X s hs).1).prod
  have hE (s : ℝ) (hs : 0<s) : (actualWpFullHeatOrbital W X (s:ℂ)).re = ∑' γ,R s γ := by
    obtain ⟨hS,h⟩ := actual_unoriented_real_orbital W ‹WP.Stable g n› X s hs
    rw [h,Complex.ofReal_re,hS.tsum_prod]
  have hb : Summable b := by
    apply summable_of_ne_finset_zero (s:=short)
    intro γ hγ
    simp only [b,ite_eq_right hγ]
  have hR (γ : Classes.Primitive Γ) : R t γ ≤ b γ+C*Real.sqrt t*R 1 γ := by
    have hl := Classes.length_pos Γ γ
    have hT := realOrbitalHeatTerm_gaussian_inverse ht hl
    by_cases hγ : γ ∈ short
    · refine hT.2.trans ?_
      simp only [b,ite_eq_left hγ]
      exact le_add_of_nonneg_right (mul_nonneg (by dsimp [C]; positivity)
        (show 0≤R 1 γ from tsum_nonneg (fun m => realOrbitalHeatTerm_nonneg one_pos hl m)))
    · have hLong : d ≤ L γ := le_of_lt (lt_of_not_ge (fun h =>
        hγ ((ActualSurface.mem_shortClassesOfFiniteArea Γ hf d γ).mpr h)))
      have hTail (m : ℕ) : realOrbitalHeatTerm t (L γ) m ≤
          C*Real.sqrt t*realOrbitalHeatTerm 1 (L γ) m :=
        realOrbitalHeatTerm_long ht ht1 hl hd m (hLong.trans (by
          dsimp [L]; nlinarith [Nat.cast_nonneg (α:=ℝ) m]))
      simp only [b,ite_eq_right hγ,zero_add, R, ←tsum_mul_left]
      exact hT.1.tsum_le_tsum hTail ((realOrbitalHeatTerm_gaussian_inverse one_pos hl).1.mul_left _)
  have htB : (∑' γ, R t γ) ≤ (∑' γ,b γ)+C*Real.sqrt t*(∑' γ,R 1 γ) := by
    have hC := (hS 1 one_pos).mul_left (C*Real.sqrt t)
    rw [←tsum_mul_left,←hb.tsum_add hC]
    exact (hS t ht).tsum_le_tsum hR (hb.add hC)
  have hbs : (∑' γ,b γ) = ∑ γ ∈ short, 2*Real.exp (-(L γ)^2/(8*t))/L γ := by
    rw [tsum_eq_sum (s:=short) (fun γ hγ => ite_eq_right hγ)]
    exact Finset.sum_congr rfl (fun γ hγ => ite_eq_left hγ)
  have h1 : (actualWpFullHeatOrbital W X (1:ℂ)).re = ∑' γ,R 1 γ := by simpa only [Complex.ofReal_one] using hE 1 one_pos
  change ENNReal.ofReal ((actualWpFullHeatOrbital W X (t:ℂ)).re) ≤
    shortGaussianEnvelope Γ hf t d + ENNReal.ofReal (C*Real.sqrt t*(actualWpFullHeatOrbital W X 1).re)
  rw [hE t ht,h1]
  refine (ENNReal.ofReal_le_ofReal htB).trans ?_
  rw [ENNReal.ofReal_add (tsum_nonneg (fun γ => by dsimp [b]; split_ifs <;> positivity [Classes.length_pos Γ γ]))
    (by exact mul_nonneg (by dsimp [C]; positivity) (tsum_nonneg (fun γ =>
      tsum_nonneg (fun m => realOrbitalHeatTerm_nonneg one_pos (Classes.length_pos Γ γ) m))))]
  apply add_le_add _ le_rfl
  rw [hbs]
  exact shortGaussianEnvelope_majorizes Γ hf t d ht

section WPMean

variable (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
  (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource B)
  (S : ClassicalBorderedSlices W0) (M : HuangBorderedModuliFamily.{u,v,w} G)
  (N : NativeBorderedFamilySource S M)

include T MI AC B W0 S M N in
/-- The original all-genera first moment and physical Gaussian cutoff give
the fixed-time reference bound uniformly over a compact density range. -/
theorem actual_wp_orbital_heat_one_uniform (a₀ : ℝ) (ha₀ : 0<a₀) :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, 3≤N₀ ∧
      ∀ g n : ℕ, N₀≤n → a₀*(g:ℝ)≤(n:ℝ) →
        Integrable (fun X : G.Moduli g n (fun _=>0) =>
          (actualWpFullHeatOrbital W0 X 1).re/(n:ℝ)) (wpProbability G g n) ∧
        (∫ X : G.Moduli g n (fun _=>0), (actualWpFullHeatOrbital W0 X 1).re/(n:ℝ)
          ∂wpProbability G g n) ≤ C := by
  let f := heatCutoffTestRe 2 (by rfl) 1
  have hf := heatCutoffTestRe_contDiff 2 (by rfl) 1
  have hOut (x : ℝ) (hx : 3 < |x|) : heatCutoff 2 (by rfl) x = 0 := by
    apply (heatCutoff 2 (by rfl)).zero_of_le_dist
    change 2+1 ≤ dist x (0:ℝ)
    rw [dist_zero_right,Real.norm_eq_abs]
    exact (show (2:ℝ)+1 ≤ 3 by norm_num).trans hx.le
  obtain ⟨D,hD⟩ := compact_HuangTest f 3 (by norm_num) hf.continuous
    (heatCutoffTestRe_even 2 (by rfl) 1) (fun x hx => by simp [f,heatCutoffTestRe,hOut x hx])
  obtain ⟨C,hC,N₀,hN₀,hMean⟩ := actual_full_orbital_uniform_first_moment_all_genera
    T MI A AC B W0 S M N f 3 D hD hf a₀ ha₀
  obtain ⟨C',c,hC',hc,hTail⟩ := actual_wp_normalized_heat_orbital_gaussian_tail W0 {1}
    isCompact_singleton (by intro z hz; rw [mem_singleton_iff.mp hz]; norm_num) (a₀⁻¹) (by positivity)
  let K := C'*Real.exp (-c*2^2)
  refine ⟨C+K,by dsimp [K]; positivity,N₀,hN₀,?_⟩
  intro g n hNn hA
  have hn3 : 3≤n := hN₀.trans hNn
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  let μ := wpProbability G g n
  let _ : IsProbabilityMeasure μ := positive_cusps_probability G g n hs (by omega)
  obtain ⟨hI,hC0⟩ := hMean g n hNn hA
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hden : (g:ℝ)/(n:ℝ) ≤ a₀⁻¹ := by
    apply (div_le_iff₀ hn).mpr
    exact ((le_div_iff₀ ha₀).2 (by simpa only [mul_comm] using hA)).trans_eq
      (by rw [div_eq_mul_inv,mul_comm])
  let Y (X : G.Moduli g n (fun _=>0)) := (actualWpFullHeatOrbital W0 X 1).re/(n:ℝ)
  let R (X : G.Moduli g n (fun _=>0)) := huangPrimitiveOrbital H X f 3/(n:ℝ)
  have hE (X : G.Moduli g n (fun _=>0)) : (actualWpCompactHeatOrbital W0 X 2 (by rfl) 1).re/(n:ℝ) = R X := by
    unfold actualWpCompactHeatOrbital
    rw [dite_eq_left hs]
    let l := sourceLift W0 g n hs X
    have h0 := (actual_compact_heat_orbital_components A T AC X l (source_actual_area_finite W0 hs X)
      (2+1) (heatCutoff 2 (by rfl)) 1).1
    have hF : f = fun u => heatCutoff 2 (by rfl) u * (geodesicHeatKernel 1 u).re := by
      funext u
      rfl
    simpa only [R,hF,show (2:ℝ)+1=3 by norm_num] using congrArg (fun a : ℝ => a/(n:ℝ)) h0
  have hDom (X : G.Moduli g n (fun _=>0)) : ‖Y X‖ ≤ |R X|+K := by
    have h := hTail hden X 2 (by rfl) 1 (by simp)
    have hp := (Complex.abs_re_le_norm _).trans h
    simp only [Complex.sub_re,←Complex.ofReal_natCast,Complex.div_ofReal_re,hE] at hp
    change |Y X-R X| ≤ K at hp
    calc
      ‖Y X‖ = |(Y X-R X)+R X| := by rw [sub_add_cancel,Real.norm_eq_abs]
      _ ≤ |Y X-R X|+|R X| := abs_add_le _ _
      _ ≤ |R X|+K := by linarith
  have hM : Measurable Y :=
    (Complex.continuous_re.measurable.comp
      (actual_wp_full_heat_orbital_measurable W0 T AC 1 (by norm_num))).div_const _
  have hRI : Integrable (fun X => |R X|+K) μ := hI.abs.add (integrable_const K)
  have hY : Integrable Y μ := hRI.mono' hM.aestronglyMeasurable (ae_of_all _ hDom)
  refine ⟨hY,?_⟩
  have hYb := integral_mono hY hRI (fun X => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hDom X))
  rw [integral_add hI.abs (integrable_const K)] at hYb
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hYb
  exact hYb.trans (add_le_add_left hC0 K)

private theorem shortGaussianRadius_bounds {t d : ℝ} (ht : 0<t) (hd : 0≤d) (j : ℕ) :
    (0 ≤ shortGaussianRadius t d j ∧ shortGaussianRadius t d j ≤ d) ∧
      shortGaussianRadius t d j ≤ Real.sqrt 8*Real.sqrt t*((j:ℝ)+1) := by
  refine ⟨⟨le_min hd (Real.sqrt_nonneg _),min_le_left _ _⟩,(min_le_right _ _).trans ?_⟩
  have hj : 1≤(j:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hr : Real.sqrt ((j:ℝ)+1)≤(j:ℝ)+1 := by
    have h : (j:ℝ)+1 ≤ ((j:ℝ)+1)^2 := by nlinarith
    simpa only [Real.sqrt_sq (show 0≤(j:ℝ)+1 by positivity)] using Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by positivity : 0≤8*t),Real.sqrt_mul (by norm_num : (0:ℝ)≤8)]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

include T MI AC B W0 S M N in
/-- First assertion of (V.14) on the actual WP source. Uniform in all
genera of bounded genus/cusp ratio, including spherical and fixed genus. -/
theorem actual_wp_small_time_orbital_mean (a₀ : ℝ) (ha₀ : 0<a₀) :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, 3≤N₀ ∧
      ∀ g n : ℕ, N₀≤n → a₀*(g:ℝ)≤(n:ℝ) → ∀ t : ℝ, 0<t → t≤1 →
        Integrable (fun X : G.Moduli g n (fun _=>0) =>
          (actualWpFullHeatOrbital W0 X (t:ℂ)).re/(n:ℝ)) (wpProbability G g n) ∧
        (∫ X : G.Moduli g n (fun _=>0), (actualWpFullHeatOrbital W0 X (t:ℂ)).re/(n:ℝ)
          ∂wpProbability G g n) ≤ C*Real.sqrt t := by
  obtain ⟨C₁,hC₁,N₁,hN₁,hOne⟩ := actual_wp_orbital_heat_one_uniform T MI AC B W0 S M N a₀ ha₀
  obtain ⟨C₂,hC₂,N₂,hN₂,hShort⟩ := actual_source_short_class_mean_all_genera T A AC MI B W0 S M N a₀ ha₀
  let d : ℝ := 1/4
  let K := (4/d^2)*Real.exp (1/4+d^2/4)
  let A (j : ℕ) := 2*Real.exp (-(j:ℝ))*((j:ℝ)+1)
  have hA0 (j : ℕ) : 0≤A j := by dsimp [A]; positivity
  have hA : Summable A := by
    have h := (Real.summable_pow_mul_exp_neg_nat_mul 1 (r:=1) one_pos).add
      (Real.summable_pow_mul_exp_neg_nat_mul 0 (r:=1) one_pos)
    convert h.mul_left 2 using 1
    ext j
    simp only [A,pow_zero,pow_one,neg_mul,one_mul]
    ring
  let C := C₂*Real.sqrt 8*(∑' j,A j)+K*C₁
  have hAS : 0 ≤ ∑' j,A j := tsum_nonneg hA0
  have hC : 0<C := by dsimp [C,K,d]; positivity
  refine ⟨C,hC,max N₁ N₂,hN₁.trans (le_max_left _ _),?_⟩
  intro g n hn hD t ht ht1
  let Ω := G.Moduli g n (fun _=>0)
  let μ := wpProbability G g n
  have hNn : 3≤n := (hN₁.trans (le_max_left _ _)).trans hn
  have hS : WP.Stable g n := by unfold WP.Stable; omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  let Bf (t : ℝ) (X : Ω) := (actualWpFullHeatOrbital W0 X (t:ℂ)).re
  let b (j : ℕ) (X : Ω) := 2*Real.exp (-(j:ℝ))*
    shortInverseClassSum (sourceLift W0 g n hS X).group (source_actual_area_finite W0 hS X) (shortGaussianRadius t d j)
  have hBfn (s : ℝ) (hs : 0<s) (X : Ω) : 0≤Bf s X :=
    (actual_wp_full_heat_orbital_real_nonnegative W0 X s hs).2
  have hd0 : 0≤d := by norm_num [d]
  have hd : 0<d := by norm_num [d]
  have hRad (j : ℕ) := shortGaussianRadius_bounds ht hd0 j
  have hShortB (j : ℕ) := hShort g n ((le_max_right _ _).trans hn) hD hS (shortGaussianRadius t d j)
    (hRad j).1.1 (hRad j).1.2
  have hbI (j : ℕ) : Integrable (b j) μ := (hShortB j).1.const_mul _
  have hb0 (j : ℕ) (X : Ω) : 0≤b j X := by
    dsimp [b,shortInverseClassSum]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun γ _=>by positivity [Classes.length_pos _ γ]))
  have hbB (j : ℕ) : (∫ X, b j X ∂μ) ≤ C₂*(n:ℝ)*Real.sqrt 8*Real.sqrt t*A j := by
    unfold b
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hShortB j).2 (by positivity)).trans ?_
    calc
      _ ≤ (2*Real.exp (-(j:ℝ)))*(C₂*(n:ℝ)*(Real.sqrt 8*Real.sqrt t*((j:ℝ)+1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hRad j).2 (by positivity)) (by positivity)
      _ = _ := by unfold A; ring
  let env (X : Ω) := ∑' j, ENNReal.ofReal (b j X)
  have hEnvM : AEMeasurable env μ := AEMeasurable.tsum (fun j => (hbI j).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hEnvI : (∫⁻ X, env X ∂μ) ≤ ENNReal.ofReal (C₂*(n:ℝ)*Real.sqrt 8*Real.sqrt t*(∑' j,A j)) := by
    unfold env
    rw [lintegral_tsum (fun j => (hbI j).aestronglyMeasurable.aemeasurable.ennreal_ofReal),←tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (by positivity) (hA0 j)) (hA.mul_left _)]
    apply ENNReal.tsum_le_tsum
    intro j
    rw [←ofReal_integral_eq_lintegral_ofReal (hbI j) (ae_of_all _ (hb0 j))]
    exact ENNReal.ofReal_le_ofReal (hbB j)
  obtain ⟨hY,hYb⟩ := hOne g n ((le_max_left _ _).trans hn) hD
  have hYI : Integrable (Bf 1) μ := by
    simpa only [Bf,Complex.ofReal_one,div_mul_cancel₀ _ hnR.ne'] using hY.mul_const (n:ℝ)
  have hYbound : (∫ X, Bf 1 X ∂μ) ≤ C₁*(n:ℝ) := by
    have h := (div_le_iff₀ hnR).mp (by simpa only [integral_div,Bf,Complex.ofReal_one] using hYb)
    exact h
  have hL : (∫⁻ X, ENNReal.ofReal (K*Real.sqrt t*Bf 1 X) ∂μ) ≤
      ENNReal.ofReal (K*Real.sqrt t*(C₁*(n:ℝ))) := by
    rw [←ofReal_integral_eq_lintegral_ofReal (hYI.const_mul _)
      (ae_of_all _ (fun X => mul_nonneg (by dsimp [K]; positivity) (hBfn 1 one_pos X))),integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hYbound (by dsimp [K]; positivity))
  have hLF (s : ℝ) (hs : 0<s) : Measurable (Bf s) :=
    Complex.continuous_re.measurable.comp
      (actual_wp_full_heat_orbital_measurable W0 T AC (s:ℂ) (by simpa only [Complex.ofReal_re] using hs))
  have hBound : (∫⁻ X, ENNReal.ofReal (Bf t X) ∂μ) ≤ ENNReal.ofReal ((C*Real.sqrt t)*(n:ℝ)) := by
    calc
      _ ≤ ∫⁻ X, env X+ENNReal.ofReal (K*Real.sqrt t*Bf 1 X) ∂μ := by
        apply lintegral_mono
        intro X
        simpa only [env,b,shortGaussianEnvelope,K,Bf,Complex.ofReal_one] using actual_wp_small_time_primitive_bound W0 hS X t d ht ht1 hd
      _ = (∫⁻ X, env X ∂μ)+(∫⁻ X, ENNReal.ofReal (K*Real.sqrt t*Bf 1 X) ∂μ) :=
        lintegral_add_left' hEnvM _
      _ ≤ ENNReal.ofReal (C₂*(n:ℝ)*Real.sqrt 8*Real.sqrt t*(∑' j,A j)) +
          ENNReal.ofReal (K*Real.sqrt t*(C₁*(n:ℝ))) := add_le_add hEnvI hL
      _ = _ := by
        rw [←ENNReal.ofReal_add (by positivity) (by dsimp [K]; positivity)]
        congr 1
        unfold C
        ring
  have htInt : Integrable (Bf t) μ := ⟨(hLF t ht).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (hBfn t ht))).mpr (hBound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨htInt.div_const _,?_⟩
  rw [integral_div]
  apply (div_le_iff₀ hnR).mpr
  change (∫ X, Bf t X ∂μ) ≤ C*Real.sqrt t*(n:ℝ)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hBfn t ht)) (hLF t ht).aestronglyMeasurable]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  rwa [ENNReal.toReal_ofReal (by positivity : 0≤C*Real.sqrt t*(n:ℝ))] at h

end WPMean

/-- On the intermediate time window all oriented terms are controlled
by the original time-two heat sum with a fixed numerical factor. -/
theorem actual_wp_orbital_heat_between_one_two {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (t : ℝ) (ht : 1 ≤ t) (ht₂ : t ≤ 2) :
    (actualWpFullHeatOrbital W X (t:ℂ)).re ≤
      (2*Real.exp (1/4)) * (actualWpFullHeatOrbital W X (2:ℂ)).re := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  let Γ := (sourceLift W g n hs X).group
  obtain ⟨hS,hSum⟩ := actual_unoriented_real_orbital W hs X t ht₀
  obtain ⟨hS₂,hSum₂⟩ := actual_unoriented_real_orbital W hs X 2 (by norm_num)
  rw [hSum, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, hSum₂,
    Complex.ofReal_re,Complex.ofReal_re,←tsum_mul_left]
  apply hS.tsum_le_tsum _ (hS₂.mul_left _)
  rintro ⟨γ,m⟩
  let l := Classes.length Γ γ
  let u := ((m:ℝ)+1)*l
  have hl : 0 < l := Classes.length_pos Γ γ
  have hu : 0 < u := by dsimp [u]; positivity
  have hW : 0 ≤ l / Real.sinh (u/2) := by
    exact div_nonneg hl.le (Real.sinh_pos_iff.mpr (half_pos hu)).le
  have hG : Real.exp (-t/4-u^2/(4*t)) ≤
      Real.exp (1/4)*Real.exp (-(2:ℝ)/4-u^2/(4*2)) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hL := div_le_div_of_nonneg_left (sq_nonneg u)
      (show 0 < 4*t by positivity) (show 4*t ≤ 4*2 by linarith)
    linarith only [ht,hL]
  have hR : Real.sqrt (4*Real.pi*2) ≤ 2*Real.sqrt (4*Real.pi*t) := by
    have h₀ := Real.sqrt_le_sqrt (show 4*Real.pi*2 ≤ 4*(4*Real.pi*t) by
      nlinarith [Real.pi_pos])
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)),show Real.sqrt (4:ℝ)=2 by norm_num] at h₀
    exact h₀
  have hR₀ : 0 < Real.sqrt (4*Real.pi*t) := by positivity
  have hR₂ : 0 < Real.sqrt (4*Real.pi*2) := by positivity
  have hInv : 1/Real.sqrt (4*Real.pi*t) ≤ 2/Real.sqrt (4*Real.pi*2) := by
    apply (div_le_div_iff₀ hR₀ hR₂).mpr
    simpa only [one_mul] using hR
  have hB := mul_le_mul hG hInv (by positivity) (by positivity)
  have hC := mul_le_mul_of_nonneg_left hB hW
  change l / Real.sinh (u/2) * (Real.exp (-t/4-u^2/(4*t))/Real.sqrt (4*Real.pi*t)) ≤
    (2*Real.exp (1/4))*(l/Real.sinh (u/2)*
      (Real.exp (-(2:ℝ)/4-u^2/(4*2))/Real.sqrt (4*Real.pi*2)))
  calc
    _ = l/Real.sinh (u/2)*(Real.exp (-t/4-u^2/(4*t))*(1/Real.sqrt (4*Real.pi*t))) := by ring
    _ ≤ _ := hC.trans_eq (by ring)

private theorem fixed_real_orbital_term_exponential {t ell d : ℝ} (ht : 0<t) (ht₂ : t≤1/2)
    (hd : 0<d) (hℓ : d ≤ ell) (m : ℕ) :
    realOrbitalHeatTerm t ell m ≤
      (Real.exp (1/4)/(d^2/16))*Real.exp (-(d^2/16)/t)*realOrbitalHeatTerm 1 ell m := by
  let a := d^2/16
  let u := ((m:ℝ)+1)*ell
  let B := Real.exp (1/4)*Real.exp (-a/t)*Real.exp (-(1:ℝ)/4-u^2/4)
  have ha : 0<a := by dsimp [a]; positivity
  have hEll : 0<ell := hd.trans_le hℓ
  have hu : 0<u := by dsimp [u]; positivity
  have hdu : d ≤ u := by
    refine hℓ.trans ?_
    calc
      ell = 1*ell := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) m)) hEll.le
  have hW : 0 ≤ ell/Real.sinh (u/2) :=
    div_nonneg hEll.le (Real.sinh_pos_iff.mpr (half_pos hu)).le
  have hD2 : d^2 ≤ u^2 := (sq_le_sq₀ hd.le hu.le).mpr hdu
  have hR := div_le_div_of_nonneg_right hD2 (show 0 ≤ 8*t by positivity)
  have hT := div_le_div_of_nonneg_left (sq_nonneg u) (show 0<8*t by positivity)
    (show 8*t ≤ 4 by linarith)
  have hQuad : u^2/(4*t) = u^2/(8*t)+u^2/(8*t) := by ring
  have hGG : Real.exp (-t/4-u^2/(4*t)) ≤ B*Real.exp (-a/t) := by
    dsimp only [B]
    repeat rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hdA : a/t+a/t = d^2/(8*t) := by dsimp [a]; ring
    simp only [neg_div]
    linarith only [hR,hT,hQuad,hdA,ht]
  have hAbs : Real.exp (-a/t) ≤ t/a := by
    rw [neg_div,Real.exp_neg]
    calc
      _ ≤ (a/t)⁻¹ := inv_anti₀ (div_pos ha ht) (by linarith [Real.add_one_le_exp (a/t)])
      _ = _ := inv_div _ _
  have hS : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hS1 : Real.sqrt t ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show t≤1 by linarith)
  have hRatio : (t/a)/Real.sqrt t = Real.sqrt t/a := by
    rw [div_div]
    apply (div_eq_div_iff (mul_pos ha hS).ne' ha.ne').mpr
    have hSq := Real.mul_self_sqrt ht.le
    calc
      _ = a*(Real.sqrt t*Real.sqrt t) := by rw [hSq]; ring
      _ = _ := by ring
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hRoot : Real.sqrt (4*Real.pi*t)=Real.sqrt (4*Real.pi)*Real.sqrt t :=
    Real.sqrt_mul (by positivity) t
  change ell/Real.sinh (u/2)*(Real.exp (-t/4-u^2/(4*t))/Real.sqrt (4*Real.pi*t)) ≤
    (Real.exp (1/4)/a)*Real.exp (-a/t)*
      (ell/Real.sinh (u/2)*(Real.exp (-(1:ℝ)/4-u^2/(4*1))/Real.sqrt (4*Real.pi*1)))
  calc
    _ ≤ ell/Real.sinh (u/2)*((B*(t/a))/Real.sqrt (4*Real.pi*t)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (hGG.trans (mul_le_mul_of_nonneg_left hAbs hb)) (Real.sqrt_nonneg _)) hW
    _ = ell/Real.sinh (u/2)*((B*(Real.sqrt t/a))/Real.sqrt (4*Real.pi)) := by
      rw [hRoot,←hRatio]
      ring
    _ ≤ ell/Real.sinh (u/2)*((B*(1/a))/Real.sqrt (4*Real.pi)) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hS1 ha.le) hb) (Real.sqrt_nonneg _)) hW
    _ = _ := by
      simp only [mul_one,B]
      ring

/-- On each fixed original source surface, a positive lower primitive
period gives the exact Gaussian decay of the full positive orbital heat
as time decreases to zero. The actual systole is supplied separately. -/
theorem actual_wp_orbital_heat_small_exponential_of_period_lower {g n : ℕ}
    (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0)) (d : ℝ) (hd : 0<d)
    (hPeriod : ∀ γ : Classes.Primitive (sourceLift W g n hs X).group,
      d ≤ Classes.length _ γ) :
    ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, 0<t → t≤1/2 →
      (actualWpFullHeatOrbital W X (t:ℂ)).re ≤ C*Real.exp (-(d^2/16)/t) := by
  let γ := (Real.exp (1/4)/(d^2/16))
  let V := (actualWpFullHeatOrbital W X (1:ℂ)).re
  have hV : 0≤V := by
    simpa only [Complex.ofReal_one] using (actual_wp_full_heat_orbital_real_nonnegative W X 1 one_pos).2
  let C := γ*V + 1
  refine ⟨C,by dsimp [C,γ]; positivity,fun t ht ht₂ => ?_⟩
  have hRaw : (actualWpFullHeatOrbital W X (t:ℂ)).re ≤
      (γ*Real.exp (-(d^2/16)/t))*V := by
    obtain ⟨h₀,h₁⟩ := actual_unoriented_real_orbital W hs X t ht
    obtain ⟨h0',h1'⟩ := actual_unoriented_real_orbital W hs X 1 one_pos
    dsimp only [V]
    rw [h₁,←Complex.ofReal_one,h1',Complex.ofReal_re,Complex.ofReal_re,←tsum_mul_left]
    apply h₀.tsum_le_tsum _ (h0'.mul_left _)
    exact fun p => fixed_real_orbital_term_exponential ht ht₂ hd (hPeriod p.1) p.2
  exact hRaw.trans (by
    calc
      _ = (γ*V)*Real.exp (-(d^2/16)/t) := by ring
      _ ≤ C*Real.exp (-(d^2/16)/t) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)

end WP.V5.Stage1.RegularizedHeat
