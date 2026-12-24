import Mathlib

/-! Actual continuous-map Volterra integrals on compact convex complex sets. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set MeasureTheory

def clipUnit (t : ℝ) : ℝ := max 0 (min 1 t)

lemma clipUnit_mem (t : ℝ) : clipUnit t∈Icc (0:ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma clipUnit_eq {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : clipUnit t=t := by
  simp only [clipUnit, min_eq_right ht.2, max_eq_right ht.1]

lemma clipUnit_continuous : Continuous clipUnit := by
  unfold clipUnit
  fun_prop

variable {K : Set ℂ} (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)

def radialPoint : C(ℝ × K, K) where
  toFun q := ⟨clipUnit q.1 • (q.2:ℂ), by
    have ht := clipUnit_mem q.1
    simpa only [smul_zero, zero_add] using
      hK h0 q.2.property (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 (clipUnit q.1))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (clipUnit_continuous.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)

def reverseRadialPoint : C(ℝ × K, K) :=
  (radialPoint hK h0).comp ⟨fun q => (1-q.1,q.2), by fun_prop⟩

def linearIntegrand (f : C(K,ℂ)) : C(ℝ×K,ℂ) where
  toFun q := (clipUnit q.1:ℂ)*f (radialPoint hK h0 q)
  continuous_toFun :=
    (Complex.continuous_ofReal.comp (clipUnit_continuous.comp continuous_fst)).mul
      (f.continuous.comp (radialPoint hK h0).continuous)

def quadraticIntegrand (f g : C(K,ℂ)) : C(ℝ×K,ℂ) where
  toFun q := f (radialPoint hK h0 q)*g (reverseRadialPoint hK h0 q)
  continuous_toFun := (f.continuous.comp (radialPoint hK h0).continuous).mul
    (g.continuous.comp (reverseRadialPoint hK h0).continuous)

variable [CompactSpace K]

/-- Integral before multiplication by p². -/
def continuousLinearPrimitive (f : C(K,ℂ)) : C(K,ℂ) :=
  ∫ t : ℝ in (0)..1, (linearIntegrand hK h0 f).curry t

/-- Integral before multiplication by p. -/
def continuousConvolution (f g : C(K,ℂ)) : C(K,ℂ) :=
  ∫ t : ℝ in (0)..1, (quadraticIntegrand hK h0 f g).curry t

lemma continuousLinearPrimitive_apply (f : C(K,ℂ)) (p : K) :
    continuousLinearPrimitive hK h0 f p =
      ∫ t : ℝ in (0)..1, (clipUnit t:ℂ)*f (radialPoint hK h0 (t,p)) := by
  change ContinuousMap.evalCLM ℝ p (∫ t : ℝ in (0)..1,
    (linearIntegrand hK h0 f).curry t)=_
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _
    ((linearIntegrand hK h0 f).curry.continuous.intervalIntegrable _ _)]
  rfl

lemma continuousConvolution_apply (f g : C(K,ℂ)) (p : K) :
    continuousConvolution hK h0 f g p = ∫ t : ℝ in (0)..1,
      f (radialPoint hK h0 (t,p))*g (reverseRadialPoint hK h0 (t,p)) := by
  change ContinuousMap.evalCLM ℝ p (∫ t : ℝ in (0)..1,
    (quadraticIntegrand hK h0 f g).curry t)=_
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _
    ((quadraticIntegrand hK h0 f g).curry.continuous.intervalIntegrable _ _)]
  rfl

/-- Canonical total extension for writing ordinary line integrals; only its
restriction to K is used by the construction. -/
def extendValue (f : C(K,ℂ)) (z : ℂ) : ℂ := by
  classical
  exact if hz : z∈K then f ⟨z,hz⟩ else 0

omit [CompactSpace K] in
@[simp] lemma extendValue_coe (f : C(K,ℂ)) (p : K) : extendValue f p=f p := by
  simp [extendValue]

omit [CompactSpace K] in
lemma extendValue_continuousOn (f : C(K,ℂ)) : ContinuousOn (extendValue f) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  simpa only [Set.domRestrict_def, extendValue_coe] using f.continuous

omit [CompactSpace K] in
lemma radialPoint_coe (p : K) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ((radialPoint hK h0 (t,p)):ℂ)=(t:ℂ)*(p:ℂ) := by
  simp [radialPoint, clipUnit_eq ht, Complex.real_smul]

omit [CompactSpace K] in
lemma reverseRadialPoint_coe (p : K) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ((reverseRadialPoint hK h0 (t,p)):ℂ)=(1-(t:ℂ))*(p:ℂ) := by
  have ht1 : 1-t∈Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
  simpa [reverseRadialPoint, Complex.ofReal_sub] using radialPoint_coe hK h0 p ht1

lemma continuousLinearPrimitive_apply_eq_extend (f : C(K,ℂ)) (p : K) :
    continuousLinearPrimitive hK h0 f p =
      ∫ t : ℝ in (0)..1, (t:ℂ)*extendValue f ((t:ℂ)*(p:ℂ)) := by
  rw [continuousLinearPrimitive_apply]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t∈Icc (0:ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht
  dsimp only
  rw [clipUnit_eq ht', ← radialPoint_coe hK h0 p ht', extendValue_coe]

lemma continuousConvolution_apply_eq_extend (f g : C(K,ℂ)) (p : K) :
    continuousConvolution hK h0 f g p = ∫ t : ℝ in (0)..1,
      extendValue f ((t:ℂ)*(p:ℂ))*extendValue g ((1-(t:ℂ))*(p:ℂ)) := by
  rw [continuousConvolution_apply]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t∈Icc (0:ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht
  dsimp only
  rw [← radialPoint_coe hK h0 p ht', ← reverseRadialPoint_coe hK h0 p ht']
  simp

/-- Undo exponential weighting, as an actual continuous map. -/
def exponentialLift (b : ℝ) (f : C(K,ℂ)) : C(K,ℂ) where
  toFun p := (Real.exp (b*‖(p:ℂ)‖):ℂ)*f p
  continuous_toFun := by fun_prop

def weightedVolterraOperator (hden : ∀ p : K, (p:ℂ)^2-1≠0)
    (b : ℝ) (u : C(K,ℂ)) : C(K,ℂ) where
  toFun p := (Real.exp (-b*‖(p:ℂ)‖):ℂ)*((p:ℂ)^2-1)⁻¹ *
    ((196/1875:ℂ)*(p:ℂ)^3 + (p:ℂ)^2*continuousLinearPrimitive hK h0 (exponentialLift b u) p +
      (1/2:ℂ)*(p:ℂ)*continuousConvolution hK h0 (exponentialLift b u) (exponentialLift b u) p)
  continuous_toFun := by
    have hi : Continuous (fun p : K => ((p:ℂ)^2-1)⁻¹) :=
      ((continuous_subtype_val.pow 2).sub continuous_const).inv₀ hden
    fun_prop

end WP.Analysis.PainleveBorel
