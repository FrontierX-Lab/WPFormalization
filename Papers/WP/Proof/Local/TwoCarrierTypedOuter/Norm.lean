import Papers.WP.Proof.Local.TwoCarrierTypedSigned.Source
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.InfiniteSum

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedOuter

/-- Four finite genuine NN moments control the entire absolute L1
series on possibly DEPENDENT physical edge spaces. -/
theorem four_nn_absolute_series
    {I:Type*}{X:I→Type*}[∀i,MeasurableSpace (X i)]
    (mu:∀i,Measure (X i))(N:Fin 4→∀i,X i→ℝ≥0∞)
    (hN:∀b i,AEMeasurable (N b i) (mu i))
    (hfinite:∀b,(∑'i,∫⁻x,N b i x ∂mu i)≠⊤)
    (K:∀i,X i→ℝ)
    (hK:∀i x,K i x=(N 0 i x).toReal-(N 1 i x).toReal-
      (N 2 i x).toReal+(N 3 i x).toReal):
    (∑'i,∫⁻x,‖K i x‖ₑ ∂mu i)≠⊤:=by
  have hbound(i:I)(x:X i):‖K i x‖ₑ≤N 0 i x+N 1 i x+N 2 i x+N 3 i x:=by
    rw [hK]
    calc
      _≤‖(N 0 i x).toReal-(N 1 i x).toReal-(N 2 i x).toReal‖ₑ+‖(N 3 i x).toReal‖ₑ:=enorm_add_le _ _
      _≤(‖(N 0 i x).toReal-(N 1 i x).toReal‖ₑ+‖(N 2 i x).toReal‖ₑ)+‖(N 3 i x).toReal‖ₑ:=
        add_le_add enorm_sub_le le_rfl
      _≤((‖(N 0 i x).toReal‖ₑ+‖(N 1 i x).toReal‖ₑ)+‖(N 2 i x).toReal‖ₑ)+‖(N 3 i x).toReal‖ₑ:=
        add_le_add (add_le_add enorm_sub_le le_rfl) le_rfl
      _≤_:=by
        simp only [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
        exact add_le_add (add_le_add (add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le)
          ENNReal.ofReal_toReal_le) ENNReal.ofReal_toReal_le
  have hi(i:I):(∫⁻x,‖K i x‖ₑ ∂mu i)≤
      (∫⁻x,N 0 i x ∂mu i)+(∫⁻x,N 1 i x ∂mu i)+(∫⁻x,N 2 i x ∂mu i)+(∫⁻x,N 3 i x ∂mu i):=by
    apply (lintegral_mono (hbound i)).trans_eq
    have h3:=lintegral_add_left' (((hN 0 i).add (hN 1 i)).add (hN 2 i)) (N 3 i)
    have h2:=lintegral_add_left' ((hN 0 i).add (hN 1 i)) (N 2 i)
    have h1:=lintegral_add_left' (hN 0 i) (N 1 i)
    simp only [Pi.add_apply] at h3 h2 h1
    rw [h3,h2,h1]
  apply ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hi)
  rw [ENNReal.tsum_add,ENNReal.tsum_add,ENNReal.tsum_add]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfinite 0,hfinite 1⟩,hfinite 2⟩,hfinite 3⟩

end WP.V5.Stage1.PairTypedOuter
