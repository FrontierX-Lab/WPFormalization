import Papers.WP.Proof.Local.AnnularFibreBounds.RootArea
import Papers.WP.Proof.Local.IntrinsicFiber.AbsoluteValue

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical
namespace WP.V5.Stage1.AnnularBound
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.FixedTuple
open WP.V5.Local.IntrinsicFiber WP.V5.Stage1.CyclicModels WP.V5.Stage1.CyclicUnfold
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification

theorem parabolic_NN_fibre_bound (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f) (B : ℝ≥0∞) (hB : ∀ a,f a≤B) :
    parabolicNNFibre R j f≤(2:ℝ≥0∞)*B*ENNReal.ofReal (2*Real.sinh (R/2)) := by
  apply (cyclic_frame_NN_bound_by_area parabolicModel _ parabolicModel_group
    {z : ℍ | z.re∈Ico 0 1} (measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable)
    (parabolic_frame_fundamental _) R j hj f hf B hB).trans
  simpa only [Set.mem_ofPred_eq,mul_comm] using mul_le_mul_left (parabolic_root_area R hR) ((2:ℝ≥0∞)*B)

/-- Universal actual cylinder bound; its constant is independent of the
physical waist L, including the limit L↓0. Complete-cover coarea may be infinite. -/
theorem hyperbolic_NN_fibre_bound (L : ℝ) (hL : 0<L) (R : ℝ) (hR : 0≤R)
    (j : ℕ) (hj : 0<j) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (B : ℝ≥0∞) (hB : ∀ a,f a≤B) :
    hyperbolicNNFibre L hL R j f≤(2:ℝ≥0∞)*B*ENNReal.ofReal (4*Real.sinh (R/2)) := by
  apply (cyclic_frame_NN_bound_by_area (hyperbolicModel L hL) _ (hyperbolicModel_group L hL)
    {z : ℍ | Real.log z.im∈Ico 0 L}
    (measurableSet_Ico.preimage (UpperHalfPlane.continuous_im.log (fun z=>z.im_ne_zero)).measurable)
    (hyperbolic_frame_fundamental L hL _) R j hj f hf B hB).trans
  simpa only [Set.mem_ofPred_eq,mul_comm] using mul_le_mul_left (hyperbolic_root_area L hL R hR) ((2:ℝ≥0∞)*B)

theorem parabolic_signed_fibre_bound (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : (Fin j→PSL2)→ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a,|f a|≤C) :
    |parabolicSignedFibre R j f|≤(2:ℝ)*C*(2*Real.sinh (R/2)) := by
  have hB:=parabolic_NN_fibre_bound R hR j hj (fun a=>ENNReal.ofReal |f a|) hf.abs.ennreal_ofReal
    (ENNReal.ofReal C) (fun a=>ENNReal.ofReal_le_ofReal (hC a))
  have hC0 : 0≤C:=(abs_nonneg (f (fun _=>1))).trans (hC _)
  have hA0 : 0≤2*Real.sinh (R/2):=by positivity
  have hTop : (2:ℝ≥0∞)*ENNReal.ofReal C*ENNReal.ofReal (2*Real.sinh (R/2))≠⊤:=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ((by norm_num : (2:ℝ≥0∞)≠⊤)) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have h:=signed_tuple_integral_le_of_absolute_bound parabolicModel R j univ (univ_tuple_invariant _ j)
    f hf (frameMeasure parabolicModel) _ hTop hB
  simpa only [parabolicSignedFibre,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hC0,ENNReal.toReal_ofReal hA0,ENNReal.toReal_ofNat] using h

theorem hyperbolic_signed_fibre_bound (L : ℝ) (hL : 0<L) (R : ℝ) (hR : 0≤R)
    (j : ℕ) (hj : 0<j) (f : (Fin j→PSL2)→ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ a,|f a|≤C) :
    |hyperbolicSignedFibre L hL R j f|≤(2:ℝ)*C*(4*Real.sinh (R/2)) := by
  have hB:=hyperbolic_NN_fibre_bound L hL R hR j hj (fun a=>ENNReal.ofReal |f a|) hf.abs.ennreal_ofReal
    (ENNReal.ofReal C) (fun a=>ENNReal.ofReal_le_ofReal (hC a))
  have hC0 : 0≤C:=(abs_nonneg (f (fun _=>1))).trans (hC _)
  have hA0 : 0≤4*Real.sinh (R/2):=by positivity
  have hTop : (2:ℝ≥0∞)*ENNReal.ofReal C*ENNReal.ofReal (4*Real.sinh (R/2))≠⊤:=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ((by norm_num : (2:ℝ≥0∞)≠⊤)) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have h:=signed_tuple_integral_le_of_absolute_bound (hyperbolicModel L hL) R j univ
    (univ_tuple_invariant _ j) f hf (frameMeasure (hyperbolicModel L hL)) _ hTop hB
  simpa only [hyperbolicSignedFibre,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hC0,ENNReal.toReal_ofReal hA0,ENNReal.toReal_ofNat] using h

end WP.V5.Stage1.AnnularBound
