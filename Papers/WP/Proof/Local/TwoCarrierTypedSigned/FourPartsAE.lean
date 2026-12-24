import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedSigned

/-- Dependent-measure four-part interchange with genuine AE measurable NN factors. Its finiteness premises are
ordinary internal analytic hypotheses; the actual pair consumer must
produce them from its proved four NN WP moments. -/
theorem dependent_four_ae_nn_integral_series
    {I:Type*}{X:I→Type*}[∀i,MeasurableSpace (X i)]
    (mu:∀i,Measure (X i))(N:Fin 4→∀i,X i→ℝ≥0∞)
    (hN:∀b i,AEMeasurable (N b i) (mu i))
    (hfinite:∀b,(∑'i,∫⁻x,N b i x ∂mu i)≠⊤)
    (K:∀i,X i→ℝ)
    (hK:∀i x,K i x=(N 0 i x).toReal-(N 1 i x).toReal-
      (N 2 i x).toReal+(N 3 i x).toReal):
    (∀i,Integrable (K i) (mu i)) ∧
    Summable (fun i=>∫x,K i x ∂mu i) ∧
    (∑'i,∫x,K i x ∂mu i)=
      (∑'i,∫⁻x,N 0 i x ∂mu i).toReal-
      (∑'i,∫⁻x,N 1 i x ∂mu i).toReal-
      (∑'i,∫⁻x,N 2 i x ∂mu i).toReal+
      (∑'i,∫⁻x,N 3 i x ∂mu i).toReal:=by
  let J:Fin 4→I→ℝ≥0∞:=fun b i=>∫⁻x,N b i x ∂mu i
  have hJ(b:Fin 4)(i:I):J b i≠⊤:=ENNReal.ne_top_of_tsum_ne_top (hfinite b) i
  have hInt(b:Fin 4)(i:I):Integrable (fun x=>(N b i x).toReal) (mu i):=
    integrable_toReal_of_lintegral_ne_top (hN b i) (hJ b i)
  have hIntEq(b:Fin 4)(i:I):(∫x,(N b i x).toReal ∂mu i)=(J b i).toReal:=
    integral_toReal (hN b i) (ae_lt_top' (hN b i) (hJ b i))
  have hIntegrable(i:I):Integrable (K i) (mu i):=by
    rw [funext (hK i)]
    exact (((hInt 0 i).sub (hInt 1 i)).sub (hInt 2 i)).add (hInt 3 i)
  have hIntegral(i:I):(∫x,K i x ∂mu i)=
      (J 0 i).toReal-(J 1 i).toReal-(J 2 i).toReal+(J 3 i).toReal:=by
    rw [funext (hK i)]
    dsimp only
    have ha:=integral_add (((hInt 0 i).sub (hInt 1 i)).sub (hInt 2 i)) (hInt 3 i)
    have hs1:=integral_sub ((hInt 0 i).sub (hInt 1 i)) (hInt 2 i)
    have hs0:=integral_sub (hInt 0 i) (hInt 1 i)
    simp only [Pi.sub_apply] at ha hs1 hs0
    rw [ha,hs1,hs0,hIntEq 0 i,hIntEq 1 i,hIntEq 2 i,hIntEq 3 i]
  have hSum(b:Fin 4):Summable (fun i=>(J b i).toReal):=ENNReal.summable_toReal (hfinite b)
  have hsigned:=(((hSum 0).sub (hSum 1)).sub (hSum 2)).add (hSum 3)
  refine ⟨hIntegrable,(summable_congr hIntegral).mpr hsigned,?_⟩
  calc
    _=∑'i,((J 0 i).toReal-(J 1 i).toReal-(J 2 i).toReal+(J 3 i).toReal):=tsum_congr hIntegral
    _=(∑'i,(J 0 i).toReal)-(∑'i,(J 1 i).toReal)-
        (∑'i,(J 2 i).toReal)+(∑'i,(J 3 i).toReal):=by
      rw [(((hSum 0).sub (hSum 1)).sub (hSum 2)).tsum_add (hSum 3),
        ((hSum 0).sub (hSum 1)).tsum_sub (hSum 2),(hSum 0).tsum_sub (hSum 1)]
    _=_:=by
      rw [←ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (hfinite 0)),
        ←ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (hfinite 1)),
        ←ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (hfinite 2)),
        ←ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (hfinite 3))]

end WP.V5.Stage1.PairTypedSigned
