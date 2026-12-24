import Papers.WP.Proof.Local.SourceSignedCutIntegral.Parts

/-! Actual signed root function on the whole unnormalized child WP product.
The physical slot average is proved, not a new integration specification. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.SignedCutIntegral
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor WP.V5.SignedWP
open WP.V5.RawFibre WP.V5.RawChildProduct WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSlots
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}

/-- A pure proof with its result stated on the literal D vector. -/
theorem child_lengths_nonnegative {n r:ℕ}(D:MulticurveCutData n r)
    (x:PositiveLengths r)(c:Fin D.components) : ∀i,0≤D.boundaryLengths x.val c i :=
  (cutLengthFace D x c).nonnegative

def signedRootValue (F:FibreFamily G){n r:ℕ}(D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))(M:ℕ)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (x:PositiveLengths r)(Y:PieceTuple (G:=G) D x.val) : ℝ :=
  ∑c:Fin D.components,if legitimateRoot D M c then
    F (D.genus c) (D.boundaryCount c) (st c) (D.boundaryLengths x.val c)
      (child_lengths_nonnegative D x c) R hR j hj f (Y c) else 0

def signedRootWPValue (F:FibreFamily G){n r:ℕ}(D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))(M:ℕ)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(x:PositiveLengths r) : ℝ :=
  ∑c:Fin D.components,if legitimateRoot D M c then
    (∫Y,F (D.genus c) (D.boundaryCount c) (st c) (D.boundaryLengths x.val c)
      (child_lengths_nonnegative D x c) R hR j hj f Y
        ∂G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c))*
      ∏i∈Finset.univ.erase c,wpVolume G (D.genus i) (D.boundaryCount i) (D.boundaryLengths x.val i)
  else 0

/-- ALL physical slots and compatible patterns give exactly the SAME root
sum. This algebraic equality makes no nonnegativity or analytic assumption. -/
theorem rawSlotValue_compact (F:FibreFamily G){n r:ℕ}(D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))(M g:ℕ)
    (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑v,D.genus v)+r+1=g+D.components)(hLarge:M+2<g)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (x:PositiveLengths r)(Y:PieceTuple (G:=G) D x.val) :
    rawSlotValue F D st M g hConnected hEuler hLarge R hR j hj f x Y=
      ∑c:Fin D.components,if legitimateRoot D M c then
        ENNReal.ofReal (F (D.genus c) (D.boundaryCount c) (st c) (D.boundaryLengths x.val c)
          (child_lengths_nonnegative D x c) R hR j hj f (Y c)) else 0 := by
  unfold rawSlotValue
  apply Finset.sum_congr rfl
  intro c _hc
  by_cases hroot:legitimateRoot D M c
  · simp only [dite_eq_left hroot,ite_eq_left hroot]
    exact actual_pattern_value_eq D c (legitimateExterior D M g hConnected hEuler hLarge c hroot) _
  · simp only [dite_eq_right hroot,ite_eq_right hroot]

variable {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
  {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
  (F:FibreFamily G)
  (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f
      ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))
  {n r:ℕ}(D:MulticurveCutData n r)(st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))


include hF in
theorem integrable_component_product (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (x:PositiveLengths r)(c:Fin D.components) :
    Integrable (fun Y:PieceTuple (G:=G) D x.val=>F (D.genus c) (D.boundaryCount c) (st c)
      (D.boundaryLengths x.val c) (child_lengths_nonnegative D x c) R hR j hj f (Y c))
        (pieceWP (G:=G) D x.val) := by
  let inst(i:Fin D.components):IsFiniteMeasure
      (G.wpMeasure (D.genus i) (D.boundaryCount i) (D.boundaryLengths x.val i)):=
    ⟨lt_top_iff_ne_top.mpr (G.finite_volume _ _ _ (st i) (child_lengths_nonnegative D x i))⟩
  exact integrable_comp_eval (integrable_actual_family W0 S F hF _ _ (st c) _ _ R hR j hj f)

include hF in
theorem child_component_NN_finite (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (x:PositiveLengths r)(c:Fin D.components) :
    (∫⁻Y:PieceTuple (G:=G) D x.val,ENNReal.ofReal (F (D.genus c) (D.boundaryCount c) (st c)
      (D.boundaryLengths x.val c) (child_lengths_nonnegative D x c) R hR j hj f (Y c))
        ∂pieceWP (G:=G) D x.val)≠⊤ := by
  have hi:=integrable_component_product W0 S F hF D st R hR j hj f x c
  have hn:(∫⁻Y:PieceTuple (G:=G) D x.val,ENNReal.ofReal |F (D.genus c) (D.boundaryCount c) (st c)
      (D.boundaryLengths x.val c) (child_lengths_nonnegative D x c) R hR j hj f (Y c)|
        ∂pieceWP (G:=G) D x.val)<⊤:=by
    simpa only [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral
  exact ne_top_of_le_ne_top hn.ne (lintegral_mono (fun Y=>ENNReal.ofReal_le_ofReal (le_abs_self _)))

include hF in
theorem integrable_signedRootValue (M:ℕ)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (x:PositiveLengths r) :
    Integrable (signedRootValue F D st M R hR j hj f x) (pieceWP (G:=G) D x.val) := by
  apply integrable_finsetSum
  intro c _hc
  by_cases hroot:legitimateRoot D M c
  · simpa only [ite_eq_left hroot] using integrable_component_product W0 S F hF D st R hR j hj f x c
  · simp only [ite_eq_right hroot]
    exact integrable_zero _ _ _

include hF in
theorem signed_child_product_factorization (M:ℕ)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (x:PositiveLengths r) :
    (∫Y:PieceTuple (G:=G) D x.val,signedRootValue F D st M R hR j hj f x Y
      ∂pieceWP (G:=G) D x.val)=signedRootWPValue F D st M R hR j hj f x := by
  let inst(i:Fin D.components):IsFiniteMeasure
      (G.wpMeasure (D.genus i) (D.boundaryCount i) (D.boundaryLengths x.val i)):=
    ⟨lt_top_iff_ne_top.mpr (G.finite_volume _ _ _ (st i) (child_lengths_nonnegative D x i))⟩
  unfold signedRootValue signedRootWPValue
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro c _hc
    by_cases hroot:legitimateRoot D M c
    · simp only [ite_eq_left hroot]
      have he:=(finite_product_integral_eval
        (fun i=>G.wpMeasure (D.genus i) (D.boundaryCount i) (D.boundaryLengths x.val i)) c
          (F (D.genus c) (D.boundaryCount c) (st c) (D.boundaryLengths x.val c)
            (child_lengths_nonnegative D x c) R hR j hj f)
          (integrable_actual_family W0 S F hF _ _ (st c) _ _ R hR j hj f)).2
      exact he.trans (mul_comm _ _)
    · simp only [ite_eq_right hroot,integral_zero]
  · intro c _hc
    by_cases hroot:legitimateRoot D M c
    · simpa only [ite_eq_left hroot] using integrable_component_product W0 S F hF D st R hR j hj f x c
    · simp only [ite_eq_right hroot]
      exact integrable_zero _ _ _


include hF in
theorem measurable_nn_slot_value (M g:ℕ)(hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑v,D.genus v)+r+1=g+D.components)(hLarge:M+2<g)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(x:PositiveLengths r) :
    Measurable (fun Y:PieceTuple (G:=G) D x.val=>
      rawSlotValue F D st M g hConnected hEuler hLarge R hR j hj f x Y) := by
  have he:=funext (rawSlotValue_compact F D st M g hConnected hEuler hLarge R hR j hj f x)
  rw [he]
  apply Finset.measurable_sum
  intro c _hc
  by_cases hroot:legitimateRoot D M c
  · simpa only [ite_eq_left hroot,Function.comp_apply] using
      ((measurable_actual_family W0 S F hF _ _ (st c) _ _ R hR j hj f).comp
        (measurable_pi_apply c)).ennreal_ofReal
  · simpa only [ite_eq_right hroot] using
      (measurable_const:Measurable (fun _:PieceTuple (G:=G) D x.val=>(0:ℝ≥0∞)))

include hF in
theorem nn_slot_lintegral_finite (M g:ℕ)(hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑v,D.genus v)+r+1=g+D.components)(hLarge:M+2<g)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(x:PositiveLengths r) :
    (∫⁻Y:PieceTuple (G:=G) D x.val,
      rawSlotValue F D st M g hConnected hEuler hLarge R hR j hj f x Y
        ∂pieceWP (G:=G) D x.val)≠⊤ := by
  rw [lintegral_congr (rawSlotValue_compact F D st M g hConnected hEuler hLarge R hR j hj f x)]
  have hm(c:Fin D.components):Measurable (fun Y:PieceTuple (G:=G) D x.val=>
      if legitimateRoot D M c then ENNReal.ofReal (F (D.genus c) (D.boundaryCount c) (st c)
        (D.boundaryLengths x.val c) (child_lengths_nonnegative D x c) R hR j hj f (Y c)) else 0):=by
    by_cases hroot:legitimateRoot D M c
    · simpa only [ite_eq_left hroot,Function.comp_apply] using
        ((measurable_actual_family W0 S F hF _ _ (st c) _ _ R hR j hj f).comp
          (measurable_pi_apply c)).ennreal_ofReal
    · simpa only [ite_eq_right hroot] using
        (measurable_const:Measurable (fun _:PieceTuple (G:=G) D x.val=>(0:ℝ≥0∞)))
  rw [lintegral_finsetSum _ (fun c _=>hm c)]
  apply ENNReal.sum_ne_top.mpr
  intro c _hc
  by_cases hroot:legitimateRoot D M c
  · simpa only [ite_eq_left hroot] using child_component_NN_finite W0 S F hF D st R hR j hj f x c
  · simp only [ite_eq_right hroot,lintegral_zero]
    exact ENNReal.zero_ne_top

include hF in
theorem nn_positive_slot_toReal (M g:ℕ)(hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑v,D.genus v)+r+1=g+D.components)(hLarge:M+2<g)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (x:PositiveLengths r)(Y:PieceTuple (G:=G) D x.val) :
    (rawSlotValue F D st M g hConnected hEuler hLarge R hR j hj (positiveTest f) x Y).toReal=
      signedRootValue F D st M R hR j hj (positiveTest f) x Y := by
  rw [rawSlotValue_compact,ENNReal.toReal_sum (by
    intro c _hc
    by_cases hroot:legitimateRoot D M c
    · simp only [ite_eq_left hroot]
      exact ENNReal.ofReal_ne_top
    · simp only [ite_eq_right hroot]
      exact ENNReal.zero_ne_top)]
  unfold signedRootValue
  apply Finset.sum_congr rfl
  intro c _hc
  by_cases hroot:legitimateRoot D M c
  · simp only [ite_eq_left hroot]
    exact ENNReal.toReal_ofReal (actual_family_positive_nonneg W0 S F hF _ _ (st c) _ _ R hR j hj f _)
  · simp only [ite_eq_right hroot,ENNReal.toReal_zero]

include hF in
theorem signedRootValue_eq_NN_parts (M g:ℕ)(hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑v,D.genus v)+r+1=g+D.components)(hLarge:M+2<g)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (x:PositiveLengths r)(Y:PieceTuple (G:=G) D x.val) :
    signedRootValue F D st M R hR j hj f x Y=
      (rawSlotValue F D st M g hConnected hEuler hLarge R hR j hj (positiveTest f) x Y).toReal-
      (rawSlotValue F D st M g hConnected hEuler hLarge R hR j hj (negativeTest f) x Y).toReal := by
  change _=_-(rawSlotValue F D st M g hConnected hEuler hLarge R hR j hj
    (positiveTest (negateTest f)) x Y).toReal
  rw [nn_positive_slot_toReal W0 S F hF D st,nn_positive_slot_toReal W0 S F hF D st]
  unfold signedRootValue
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _hc
  by_cases hroot:legitimateRoot D M c
  · simp only [ite_eq_left hroot]
    exact actual_family_parts W0 S F hF _ _ (st c) _ _ R hR j hj f _
  · simp only [ite_eq_right hroot,sub_self]

include hF in
theorem signed_child_product_NN_parts (M g:ℕ)(hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑v,D.genus v)+r+1=g+D.components)(hLarge:M+2<g)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(x:PositiveLengths r) :
    signedRootWPValue F D st M R hR j hj f x=
      (∫⁻Y:PieceTuple (G:=G) D x.val,
        rawSlotValue F D st M g hConnected hEuler hLarge R hR j hj (positiveTest f) x Y
          ∂pieceWP (G:=G) D x.val).toReal-
      (∫⁻Y:PieceTuple (G:=G) D x.val,
        rawSlotValue F D st M g hConnected hEuler hLarge R hR j hj (negativeTest f) x Y
          ∂pieceWP (G:=G) D x.val).toReal := by
  have hp:=measurable_nn_slot_value W0 S F hF D st M g hConnected hEuler hLarge R hR j hj (positiveTest f) x
  have hn:=measurable_nn_slot_value W0 S F hF D st M g hConnected hEuler hLarge R hR j hj (negativeTest f) x
  have hpi:=nn_slot_lintegral_finite W0 S F hF D st M g hConnected hEuler hLarge R hR j hj (positiveTest f) x
  have hni:=nn_slot_lintegral_finite W0 S F hF D st M g hConnected hEuler hLarge R hR j hj (negativeTest f) x
  rw [←signed_child_product_factorization W0 S F hF D st M R hR j hj f x,
    integral_congr_ae (Filter.Eventually.of_forall
      (signedRootValue_eq_NN_parts W0 S F hF D st M g hConnected hEuler hLarge R hR j hj f x)),
    integral_sub (integrable_toReal_of_lintegral_ne_top hp.aemeasurable hpi)
      (integrable_toReal_of_lintegral_ne_top hn.aemeasurable hni),
    integral_toReal hp.aemeasurable (ae_lt_top hp hpi),
    integral_toReal hn.aemeasurable (ae_lt_top hn hni)]

end WP.V5.SignedCutIntegral
