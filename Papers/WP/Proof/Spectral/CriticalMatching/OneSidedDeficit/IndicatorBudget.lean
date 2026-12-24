import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.ActualSpectralDeficit
open Set MeasureTheory
open scoped ENNReal

/-- A cap controls a bad-event contribution by its probability plus the
actual L1 tail. No probability law or uniform-integrability field is used. -/
lemma bad_count_lintegral_budget {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)
    (Z:Ω→ℕ)(E:Set Ω)(hE:MeasurableSet E)(K:ℕ) :
    (∫⁻x,E.indicator (fun y=>(Z y:ENNReal)) x ∂μ) ≤
      (K:ENNReal)*μ E+∫⁻x,if K < Z x then (Z x:ENNReal) else 0 ∂μ := by
  have hpoint:∀x,E.indicator (fun y=>(Z y:ENNReal)) x ≤
      E.indicator (fun _=>(K:ENNReal)) x+(if K < Z x then (Z x:ENNReal) else 0):=by
    intro x
    by_cases hx:x∈E
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      by_cases hK:K < Z x
      · rw [ite_eq_left hK]
        exact le_add_self
      · rw [ite_eq_right hK,add_zero]
        exact_mod_cast le_of_not_gt hK
    · rw [indicator_of_notMem hx]
      exact bot_le
  calc
    _ ≤ ∫⁻x,E.indicator (fun _=>(K:ENNReal)) x+
        (if K < Z x then (Z x:ENNReal) else 0) ∂μ:=lintegral_mono hpoint
    _ = _:=by
      rw [lintegral_add_left (measurable_const.indicator hE),lintegral_indicator_const hE]

/-- Exact monotone subtraction against the real actual count. The lower
buffer count only enters the honest failure event; it is not identified
with the spectral count. -/
lemma deficit_lintegral_budget {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)
    (Z Zbuffer:Ω→ℕ)(N:Ω→ENNReal)(hZ:Measurable Z)(hbuffer:Measurable Zbuffer)
    (hBad:MeasurableSet {x | ¬(Zbuffer x:ENNReal) ≤ N x})(K:ℕ) :
    (∫⁻x,(Z x:ENNReal)-N x ∂μ) ≤
      (∫⁻x,((Z x-Zbuffer x:ℕ):ENNReal) ∂μ)+
        ((K:ENNReal)*μ {x | ¬(Zbuffer x:ENNReal) ≤ N x}+
          ∫⁻x,if K < Z x then (Z x:ENNReal) else 0 ∂μ) := by
  let E:Set Ω:={x | ¬(Zbuffer x:ENNReal) ≤ N x}
  have hpoint:∀x,(Z x:ENNReal)-N x ≤
      ((Z x-Zbuffer x:ℕ):ENNReal)+E.indicator (fun y=>(Z y:ENNReal)) x:=by
    intro x
    by_cases hx:(Zbuffer x:ENNReal) ≤ N x
    · have hn:x∉E:=by exact fun h=>h hx
      rw [indicator_of_notMem hn,add_zero,ENNReal.natCast_sub]
      exact tsub_le_tsub_left hx _
    · have he:x∈E:=hx
      rw [indicator_of_mem he]
      exact tsub_le_self.trans le_add_self
  have hdiff:Measurable (fun x=>((Z x-Zbuffer x:ℕ):ENNReal)):=
    (measurable_of_countable (fun j:ℕ=>(j:ENNReal))).comp (hZ.sub hbuffer)
  calc
    _ ≤ ∫⁻x,((Z x-Zbuffer x:ℕ):ENNReal)+E.indicator (fun y=>(Z y:ENNReal)) x ∂μ:=
      lintegral_mono hpoint
    _ = (∫⁻x,((Z x-Zbuffer x:ℕ):ENNReal) ∂μ)+∫⁻x,E.indicator (fun y=>(Z y:ENNReal)) x ∂μ:=
      lintegral_add_left hdiff _
    _ ≤ _:=add_le_add le_rfl (bad_count_lintegral_budget μ Z E hBad K)

end WP.V5.Stage1.ActualSpectralDeficit
