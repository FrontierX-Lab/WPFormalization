import Papers.WP.Proof.Local.AnnularJointBorel.Window

/-! The literal U_{j,L} as a bounded Borel real length weight. Extension by
zero outside positive physical lengths leaves all source fibres unchanged. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u v w z
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.AnnularMean
open WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.Local.AnnularBorel
open WP.V5.Stage1.AnnularBound WP.V5.Stage1.CyclicModels

/-- Literal positive-length U, zero outside its physical domain. -/
def annularWeight (R:ℝ)(j:ℕ)(f:WindowTuple R j→ℝ):ℝ→ℝ:=
 Function.extend (Subtype.val:Ioi (0:ℝ)→ℝ)
   (fun L=>hyperbolicWindowFibre L.val L.property R j f) (fun _=>0)

theorem annularWeight_pos (R:ℝ)(j:ℕ)(f:WindowTuple R j→ℝ)(L:ℝ)(hL:0<L):
 annularWeight R j f L=hyperbolicWindowFibre L hL R j f:=
 Subtype.val_injective.extend_apply _ _ ⟨L,hL⟩

theorem annularWeight_nonpos (R:ℝ)(j:ℕ)(f:WindowTuple R j→ℝ)(L:ℝ)(hL:L≤0):
 annularWeight R j f L=0:=by
 apply Function.extend_apply'
 rintro ⟨t,ht⟩
 have hp:0<L:=ht ▸ t.property
 exact (not_lt_of_ge hL) hp

theorem measurable_annularWeight (R:ℝ)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ)
 (hf:Measurable f)(C:ℝ)(hC:∀a,|f a|≤C):Measurable (annularWeight R j f):=
 (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurable_extend
   (measurable_hyperbolicWindowFibre R j hj f hf C hC) measurable_const

/-- ONE radius-dependent constant before ALL positive orders, all original
bounded Borel tests of norm <=1 and every physical length. Orders >2 vanish
by the genuine primitive cyclic classification, not a model convention. -/
theorem all_order_uniform_annular_weights (R:ℝ):
 ∃K:ℝ,0<K ∧∀(j:ℕ),0<j→∀f:WindowTuple R j→ℝ,Measurable f→
   (∀a,|f a|≤1)→Measurable (annularWeight R j f) ∧
     |parabolicWindowFibre R j f|≤K ∧∀L:ℝ,|annularWeight R j f L|≤K:=by
 obtain ⟨K,hK,hBounds⟩:=uniform_borel_small_order_window_fibres R
 refine ⟨K,hK,?_⟩
 intro j hj f hf hb
 refine ⟨measurable_annularWeight R j hj f hf 1 hb,?_,?_⟩
 · by_cases hSmall:j≤2
   · have hc:j=1∨j=2:=by omega
     simpa only [max_eq_left zero_le_one,mul_one] using (hBounds j hc f hf 1 hb).2.1
   · have hz:=(window_fibres_vanish_above_two 1 (by norm_num) R j (by omega) f).1
     rw [hz,abs_zero]
     exact hK.le
 · intro L
   by_cases hL:0<L
   · rw [annularWeight_pos R j f L hL]
     by_cases hSmall:j≤2
     · have hc:j=1∨j=2:=by omega
       simpa only [max_eq_left zero_le_one,mul_one] using (hBounds j hc f hf 1 hb).2.2 ⟨L,hL⟩
     · rw [(window_fibres_vanish_above_two L hL R j (by omega) f).2,abs_zero]
       exact hK.le
   · rw [annularWeight_nonpos R j f L (le_of_not_gt hL),abs_zero]
     exact hK.le

end WP.V5.AnnularMean
