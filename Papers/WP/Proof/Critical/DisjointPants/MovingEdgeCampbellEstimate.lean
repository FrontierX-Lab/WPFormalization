import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeCampbell
import Papers.WP.Proof.Volumes.MovingEdgeBoundaryVolume
import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedPants.BoxIntegral
import Papers.WP.Proof.Marked.ExternalBoundaryPermutation

/-! The actual growing-window Campbell integral compared with its
factorized sinh reference on the same original WP surfaces. -/
noncomputable section
set_option autoImplicit false

namespace WP.V5.Critical.DisjointPants

open WP WP.External WP.RandomGeometry WP.V5.Stage1.FixedPants
open MeasureTheory Set Filter Asymptotics
open scoped BigOperators ENNReal _root_.Topology

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include MI in
/-- Formula (K.8) transfers to (K.9) uniformly in every measurable
rectangle contained in the growing box. The factorized leading mean
keeps the exact finite WP cusp-volume ratio and cusp-label factor. -/
theorem moving_edge_campbell_growing_rectangle (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ (g n : ℕ), g₀ ≤ g → 2*r ≤ n →
      ((n-r : ℕ) : ℝ) ≤ Real.sqrt g → ∀ S : ℝ, 0 ≤ S →
      ∀ I : Fin r → Set ℝ, (∀ i, MeasurableSet (I i)) → (∀ i, I i ⊆ Icc 0 S) →
      let ε := C * ((((n-r : ℕ) : ℝ)+1)/g) * (1+r*S)^(r+2)
      let ref := ((n.descFactorial (2*r):ℝ)/((2:ℝ)^r*cuspVolume G g n)) *
        cuspVolume G g (n-r) * ∏ i, ∫ s in I i, 2*Real.sinh (s/2)
      let m := ∫⁻ X : G.Moduli g n (fun _ => 0), (windowCount T X S I : ℝ≥0∞)
        ∂wpProbability G g n
      ENNReal.ofReal ((1-ε)*ref) ≤ m ∧ m ≤ ENNReal.ofReal ((1+ε)*ref) := by
  obtain ⟨C,hC,g₀,hVolume⟩ := moving_edge_boundary_volume_K8 P G r
  refine ⟨C,hC,max 3 g₀,?_⟩
  intro g n hg hn hMark S _hS I hI hIS
  dsimp only
  let m := n-r
  let hr : r ≤ m := by dsimp [m]; omega
  let Q := (n.descFactorial (2*r):ℝ)/((2:ℝ)^r*cuspVolume G g n)
  let V := cuspVolume G g m
  let ε := C * (((m:ℝ)+1)/g) * (1+r*S)^(r+2)
  let E := {x : Fin r → ℝ | ∀ i, x i ∈ I i}
  let w (x : Fin r → ℝ) := ∏ i, 2*Real.sinh (x i/2)
  let f (x : Fin r → ℝ) := wpVolume G g m (activeBoundaryLengths hr x)*∏ i, x i
  let F (x : Fin r → ℝ) := boundaryVolumeModel P g m (activeBoundaryLengths hr x)*∏ i, x i
  have hg₃ : 3 ≤ g := (le_max_left _ _).trans hg
  have hstab : Stable g m := by unfold Stable; omega
  have h0 (x : Fin r → ℝ) (hx : x ∈ E) (i : Fin r) : 0 ≤ x i := (hIS i (hx i)).1
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hE : MeasurableSet E := pants_window_set_measurable I hI
  have hAgree : EqOn f F E := by
    intro x hx
    dsimp only [f,F]
    rw [Geometry.wpVolume_eq_boundaryVolumeModel P G g m _ hstab
      (activeBoundaryLengths_nonneg hr x (h0 x hx))]
  have hComp : E ⊆ Icc (0 : Fin r → ℝ) (fun _ => S) := fun x hx =>
    ⟨h0 x hx,fun i => (hIS i (hx i)).2⟩
  have hB : Continuous (boundaryVolumeModel P g m) := by unfold boundaryVolumeModel; fun_prop
  have hF : Continuous F := (hB.comp (activeBoundaryLengths_continuous hr)).mul (by fun_prop)
  have hf : IntegrableOn f E := (integrableOn_congr_fun hAgree hE).mpr
    (hF.integrableOn_Icc.mono_set hComp)
  have hw : Continuous w := by dsimp only [w]; fun_prop
  have hw₁ : IntegrableOn (fun x => ((1-ε)*V)*w x) E :=
    ((continuous_const.mul hw).integrableOn_Icc).mono_set hComp
  have hw₂ : IntegrableOn (fun x => ((1+ε)*V)*w x) E :=
    ((continuous_const.mul hw).integrableOn_Icc).mono_set hComp
  have hPoint (x : Fin r → ℝ) (hx : x ∈ E) :
      ((1-ε)*V)*w x ≤ f x ∧ f x ≤ ((1+ε)*V)*w x := by
    have hl := fun i => hIS i (hx i)
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hr
    have hbind (x₀ : Fin r → ℝ) (hx₀ : ∀ i, 0 ≤ x₀ i) :
        wpVolume G g m (activeBoundaryLengths hr x₀) =
          wpVolume G g (q+r) (Fin.append (fun _ : Fin q => 0) x₀) := by
      have hStable : Stable g (q+r) := by unfold Stable; omega
      have hRight : ∀ i, 0 ≤ (Fin.append (fun _ : Fin q => 0) x₀) i :=
        (Fin.forall_fin_add _).mpr ⟨fun i => by simp,fun i => by simpa using hx₀ i⟩
      rw [Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hstab (activeBoundaryLengths_nonneg hr _ hx₀),
        Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hStable hRight,
        boundaryVolumeModel_zero_prefix_eq_suffix]
      have hmodel (m' : ℕ) (hm' : m'=r+q) (hr' : r ≤ m') :
          boundaryVolumeModel P g m' (activeBoundaryLengths hr' x₀) =
            boundaryVolumeModel P g (r+q) (Fin.append x₀ (fun _ : Fin q => 0)) := by
        subst m'
        rw [activeBoundaryLengths_append]
      exact hmodel m hq hr
    have hqr : q+r=m := by omega
    have hmark : ((q+r:ℕ):ℝ) ≤ Real.sqrt g := by rw [hqr]; exact hMark
    obtain ⟨e,he,hVe⟩ := hVolume g q ((le_max_right _ _).trans hg) hmark S _hS x hl
    rw [hqr] at he
    have hVE : cuspVolume G g (q+r) = V := congrArg (cuspVolume G g) hqr
    have hp : ((∏ i, if x i=0 then 1 else Real.sinh (x i/2)/(x i/2))*(∏ i, x i)) = w x := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      by_cases H : x i = 0
      · simp [H]
      · rw [ite_eq_right H]
        field_simp
    have hfx : f x = (1+e)*(V*w x) := by
      dsimp only [f]
      rw [hbind x (h0 x hx),hVe,hVE,←hp]
      ring
    have hw0 : 0 ≤ w x := by
      apply Finset.prod_nonneg
      exact fun i _ => mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr (div_nonneg (h0 x hx i) (by norm_num)))
    have he' : |e| ≤ ε := he
    rw [hfx]
    constructor
    · calc
        _ = (1-ε)*(V*w x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp he').1]) (mul_nonneg hV hw0)
    · calc
        _ ≤ (1+ε)*(V*w x) := mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp he').2]) (mul_nonneg hV hw0)
        _ = _ := by ring
  have hFubini : (∫ x in E, w x) = ∏ i, ∫ s in I i, 2*Real.sinh (s/2) := by
    have he : E = univ.pi I := by ext x; simp [E]
    rw [he,volume_pi,Measure.restrict_pi_pi,integral_fintype_prod_eq_prod
      (fun (_ : Fin r) (s : ℝ) => 2*Real.sinh (s/2))]
  have hm₁ := setIntegral_mono_on hw₁ hf hE (fun x hx => (hPoint x hx).1)
  have hm₂ := setIntegral_mono_on hf hw₂ hE (fun x hx => (hPoint x hx).2)
  rw [integral_const_mul,hFubini] at hm₁ hm₂
  rw [moving_edge_campbell_K9 T MI hg₃ hn S I hI hIS]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    exact (show _ = Q*(((1-ε)*V)*∏ i, ∫ s in I i, 2*Real.sinh (s/2)) by ring).trans_le
      (mul_le_mul_of_nonneg_left hm₁ hQ)
  · apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hm₂ hQ).trans_eq (by ring)

/-- The uniform Campbell rectangle error tends to zero under the source
sublogarithmic growth of the waist bound. -/
theorem moving_edge_campbell_boundary_error_tendsto_zero
    (C : ℝ) (hC : 0 ≤ C) (r : ℕ) (n : ℕ → ℕ) (S : ℕ → ℝ)
    (hMark : ∀ᶠ g in atTop, (((n g-r:ℕ):ℝ)) ≤ Real.sqrt g)
    (hS : ∀ᶠ g in atTop, 0 ≤ S g)
    (hlog : (fun g : ℕ => S g) =o[atTop] (fun g => Real.log (g:ℝ))) :
    Tendsto (fun g => C*(((((n g-r:ℕ):ℝ))+1)/g)*(1+r*S g)^(r+2)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun g : ℕ => Real.log (g:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₂ := (isLittleO_log_rpow_rpow_atTop ((r+2:ℕ):ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  simp only [Real.rpow_natCast,←Real.sqrt_eq_rpow] at h₂
  have hNat : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLim := (h₂.comp hNat).const_mul (2*C*((r:ℝ)+1)^(r+2))
  rw [mul_zero] at hLim
  apply squeeze_zero' (hS.mono (fun g hg => by positivity)) ?_ hLim
  have hsmall := hlog.tendsto_div_nhds_zero.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [eventually_ge_atTop (1:ℕ),hMark,hS,hsmall,h₁.eventually_ge_atTop 1]
    with g hg hM hSg hSG hlogg
  have hgR : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hg₀ : (0:ℝ) < g := zero_lt_one.trans_le hgR
  have hgS : (1:ℝ) ≤ Real.sqrt g := by simpa using Real.sqrt_le_sqrt hgR
  have hgS₀ : 0 < Real.sqrt (g:ℝ) := Real.sqrt_pos.mpr hg₀
  have hLog₀ : 0 < Real.log (g:ℝ) := zero_lt_one.trans_le hlogg
  have hSbound : S g ≤ Real.log (g:ℝ) := by
    change S g/Real.log (g:ℝ) < 1 at hSG
    simpa only [one_mul] using ((div_lt_iff₀ hLog₀).mp hSG).le
  have hpoly : (1+r*S g)^(r+2) ≤ (((r:ℝ)+1)*Real.log (g:ℝ))^(r+2) := by
    apply pow_le_pow_left₀ (by positivity) _ _
    have hr := mul_le_mul_of_nonneg_left hSbound (Nat.cast_nonneg (α:=ℝ) r)
    nlinarith only [hr,hlogg]
  have hMbound : (((n g-r:ℕ):ℝ)+1)/(g:ℝ) ≤ 2/Real.sqrt g := by
    calc
      _ ≤ (2*Real.sqrt g)/(g:ℝ) := div_le_div_of_nonneg_right (by linarith) hg₀.le
      _ = _ := (div_eq_div_iff hg₀.ne' hgS₀.ne').mpr (by
        rw [mul_assoc,←pow_two,Real.sq_sqrt hg₀.le])
  calc
    _ ≤ C*(2/Real.sqrt g)*(((r:ℝ)+1)*Real.log (g:ℝ))^(r+2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hMbound hC) hpoly (by positivity) (by positivity)
    _ = _ := by
      simp only [Function.comp_apply,mul_pow]
      ring

end WP.V5.Critical.DisjointPants
