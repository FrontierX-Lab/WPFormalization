import Papers.WP.Proof.HigherOrder.V5ActualNormalizedCentralCharts
import Papers.WP.Proof.Volumes.LocalComparisonModel
import Papers.WP.Proof.Volumes.CompactModelRealTrace
set_option maxHeartbeats 2200000
noncomputable section
namespace WP.HigherOrder.V5
open WP.Analysis Set

lemma normalized_phase_leading_trace (P:PsiTheory) (g p k:ℕ) (hs:Stable g p)
    (x u:ℝ) (hx:x∈Ioo (0:ℝ) xCritical)
    (hk:(k:ℝ)=(complexity g p:ℝ)*Psi x)
    (hxt:x*Real.exp (u/Real.sqrt ((complexity g p:ℝ)*euler Psi x))∈Ioo (0:ℝ) xCritical)
    (L B:ℂ→ℂ)
    (hL:L (u:ℂ)=(((complexity g p:ℝ)*(extractionS (x*Real.exp (u/Real.sqrt ((complexity g p:ℝ)*euler Psi x)))-
      extractionS x-Psi x*(u/Real.sqrt ((complexity g p:ℝ)*euler Psi x))):ℝ):ℂ))
    (hB:B (u:ℂ)=((Real.log (extractionB p (x*Real.exp (u/Real.sqrt ((complexity g p:ℝ)*euler Psi x))))-
      Real.log (extractionB p x):ℝ):ℂ)) :
    Complex.exp (L (u:ℂ)+B (u:ℂ))=localFiniteMarkedTrace P g p k 0 x u := by
  let h:ℝ := complexity g p
  let sigma:ℝ := Real.sqrt (h*euler Psi x)
  let xt:ℝ := x*Real.exp (u/sigma)
  have hb0:0 < extractionB p x := extractionB_pos_interior p x ⟨hx.1.le,hx.2⟩
  have hbt:0 < extractionB p xt := extractionB_pos_interior p xt ⟨hxt.1.le,hxt.2⟩
  have hlog:Real.exp (Real.log (extractionB p xt)-Real.log (extractionB p x))=
      extractionB p xt/extractionB p x := by rw [Real.exp_sub,Real.exp_log hbt,Real.exp_log hb0]
  have hreal:Real.exp (h*(extractionS xt-extractionS x-Psi x*(u/sigma))+
      (Real.log (extractionB p xt)-Real.log (extractionB p x)))=
      Real.exp (-(h*Psi x)*u/sigma)*(Real.exp (h*(extractionS xt-extractionS x))*
        extractionB p xt/extractionB p x) := by
    rw [show h*(extractionS xt-extractionS x-Psi x*(u/sigma))+
      (Real.log (extractionB p xt)-Real.log (extractionB p x))=
      (-(h*Psi x)*u/sigma)+(h*(extractionS xt-extractionS x))+
      (Real.log (extractionB p xt)-Real.log (extractionB p x)) by ring,
      Real.exp_add,Real.exp_add,hlog]
    ring
  rw [hL,hB,←Complex.ofReal_add,←Complex.ofReal_exp]
  unfold localFiniteMarkedTrace
  simp only [realFiniteMarkedFactor,zero_add,Finset.sum_range_one,markedCoefficient_zero,pow_zero,
    div_one,mul_one]
  rw [markedModel_ratio_extractionB g p hs x xt ⟨hx.1.le,hx.2⟩ ⟨hxt.1.le,hxt.2⟩]
  change (Real.exp (h*(extractionS xt-extractionS x-Psi x*(u/sigma))+
      (Real.log (extractionB p xt)-Real.log (extractionB p x))):ℂ)=_
  rw [hreal]
  have hkc:(k:ℂ)=((h*Psi x:ℝ):ℂ) := by exact_mod_cast hk
  rw [hkc]
  have harg: -((h*Psi x:ℝ):ℂ)*(u:ℂ)/(sigma:ℂ)=((-(h*Psi x)*u/sigma:ℝ):ℂ) := by
    push_cast
    ring
  rw [harg,←Complex.ofReal_exp,←Complex.ofReal_mul]

lemma normalized_phase_builds_leading_model (P:PsiTheory) (g p k:ℕ) (hs:Stable g p)
    (x R:ℝ) (hx:x∈Ioo (0:ℝ) xCritical)
    (hk:(k:ℝ)=(complexity g p:ℝ)*Psi x) (L B:ℂ→ℂ)
    (hLa:AnalyticOnNhd ℂ L (Metric.ball 0 R)) (hBa:AnalyticOnNhd ℂ B (Metric.ball 0 R))
    (hphysical:∀ u:ℝ, |u| < R → x*Real.exp (u/Real.sqrt ((complexity g p:ℝ)*euler Psi x))∈Ioo (0:ℝ) xCritical)
    (htrace:∀ u:ℝ, |u| < R →
      L (u:ℂ)=(((complexity g p:ℝ)*(extractionS (x*Real.exp (u/Real.sqrt ((complexity g p:ℝ)*euler Psi x)))-
        extractionS x-Psi x*(u/Real.sqrt ((complexity g p:ℝ)*euler Psi x))):ℝ):ℂ) ∧
      B (u:ℂ)=((Real.log (extractionB p (x*Real.exp (u/Real.sqrt ((complexity g p:ℝ)*euler Psi x))))-
        Real.log (extractionB p x):ℝ):ℂ)) :
    IsLocalFiniteMarkedModel P g p k 0 x R (fun w=>Complex.exp (L w+B w)) := by
  refine ⟨fun w hw=>((hLa w hw).add (hBa w hw)).cexp,?_⟩
  intro u hu
  exact ⟨hphysical u hu,normalized_phase_leading_trace P g p k hs x u hx hk (hphysical u hu) L B
    (htrace u hu).1 (htrace u hu).2⟩
end WP.HigherOrder.V5
