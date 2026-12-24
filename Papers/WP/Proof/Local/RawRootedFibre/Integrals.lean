import Papers.WP.Proof.Local.RawRootedFibre.Joint

/-! Source-facing signed WP integrals of the unique actual fibre family.
The old quotient-lift values remain proof witnesses, not new DATA parameters. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.RawFibre
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.Local.SupportFibreConjugacy WP.V5.Spectral
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor WP.V5.SignedWP

/-- Ordinary positive and negative test parts on the ORIGINAL window. -/
def positiveTest {R:ℝ}{j:ℕ}(f:BorelWindowTest R j) : BorelWindowTest R j :=
  ⟨fun a=>max (f.val a) 0,f.property.1.max measurable_const,by
    obtain ⟨C,hC,hfC⟩:=f.property.2
    refine ⟨C,hC,fun a=>?_⟩
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hfC a)) hC⟩

def negateTest {R:ℝ}{j:ℕ}(f:BorelWindowTest R j) : BorelWindowTest R j :=
  ⟨fun a=> -f.val a,f.property.1.neg,by
    obtain ⟨C,hC,hfC⟩:=f.property.2
    exact ⟨C,hC,fun a=>by simpa only [abs_neg] using hfC a⟩⟩

def negativeTest {R:ℝ}{j:ℕ}(f:BorelWindowTest R j) : BorelWindowTest R j :=
  positiveTest (negateTest f)

@[simp] theorem extend_negateTest {R:ℝ}{j:ℕ}(f:BorelWindowTest R j)(a:Fin j→PSL2) :
    extendWindowTest (negateTest f).val a= -extendWindowTest f.val a := by
  unfold extendWindowTest negateTest
  split_ifs <;> simp_all

@[simp] theorem extend_positiveTest {R:ℝ}{j:ℕ}(f:BorelWindowTest R j)(a:Fin j→PSL2) :
    extendWindowTest (positiveTest f).val a=max (extendWindowTest f.val a) 0 := by
  unfold extendWindowTest positiveTest
  split_ifs <;> simp_all

@[simp] theorem extend_negativeTest {R:ℝ}{j:ℕ}(f:BorelWindowTest R j)(a:Fin j→PSL2) :
    extendWindowTest (negativeTest f).val a=max (-extendWindowTest f.val a) 0 := by
  unfold extendWindowTest negativeTest positiveTest negateTest
  split_ifs <;> simp_all

lemma actualFibre_zero (Gamma:WP.V5.Local.WordLines.CoreGroup)(R:ℝ)(j:ℕ) :
    actualFibre R j (fun _=>0) Gamma=0 := by
  rw [actualFibre_eq_frame Gamma R j _ measurable_const]
  have hz(fr:FrameBundle Gamma.val):quotientRawTupleValue Gamma R j (fun _=>0) fr=0:=by
    refine Quotient.inductionOn fr ?_
    intro x
    change rawTupleValue Gamma.val R j (fun _=>0) x=0
    simp [rawTupleValue]
  simp only [hz,lintegral_zero]

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
  {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
  (F:FibreFamily G)
  (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f
      ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

include hF in
theorem family_value (g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(Y:G.Moduli g n L) :
    F g n st L hL R hR j hj f Y=
      sameGSignedFibre (W0.typeData g n st) (S.typeSource g n st)
        L hL R j (extendWindowTest f.val) Y := by
  let q:=((S.typeSource g n st).toOriginal L hL).symm Y
  obtain ⟨rho,hrho⟩:∃rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L,
      toModuli rho=q:=Quot.exists_rep q
  have hy:((S.typeSource g n st).toOriginal L hL) (toModuli rho)=Y:=by
    rw [hrho]
    exact ((S.typeSource g n st).toOriginal L hL).apply_symm_apply Y
  rw [←hy,hF,sameGSignedFibre_toOriginal,signedModuliFibre_toModuli]

include hF in
/-- A nonnegative test part is the finite ACTUAL NN fibre, not merely an
arbitrary real function sharing the same expected integral. -/
theorem family_positive_represented (g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L) :
    ENNReal.ofReal (F g n st L hL R hR j hj (positiveTest f)
      ((S.typeSource g n st).toOriginal L hL (toModuli rho)))=
      actualFibre R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho) := by
  obtain ⟨C,hC,hbound⟩:=(positiveTest f).property.2
  have hp:=represented_window_signed_parts (W0.typeData g n st) R hR L rho j
    (positiveTest f).val (positiveTest f).property.1 C hC hbound
  have hplus:(fun a=>ENNReal.ofReal (extendWindowTest (positiveTest f).val a))=
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a)):=by
    funext a
    rw [extend_positiveTest]
    by_cases h:0≤extendWindowTest f.val a
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h),ENNReal.ofReal_zero,ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]
  have hminus:(fun a=>ENNReal.ofReal (-extendWindowTest (positiveTest f).val a))=
      (fun _=>0):=by
    funext a
    rw [extend_positiveTest]
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (le_max_right _ _))
  rw [hF,hp.2.2.2.2,hplus,hminus,actualFibre_zero,ENNReal.toReal_zero,sub_zero,
    ENNReal.ofReal_toReal]
  exact hp.2.1 |> fun h=>by simpa only [hplus] using h

/-- Literal unnormalized source I_f, all positive tuple orders explicit. -/
def sourceWPIntegral (h a k:ℕ)(st:WP.Stable h (a+k))(x:Fin k→ℝ)(hx:∀i,0<x i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) : ℝ :=
  ∫Y,F h (a+k) st (carrierBoundaryLengths a x) (carrier_lengths_nonnegative a x hx)
    R hR j hj f Y ∂G.wpMeasure h (a+k) (carrierBoundaryLengths a x)

/-- P=2*pi^2 and INTEGER exponent, before any asymptotic density rewrite. -/
def sourceNormalizedPlanarIntegral (a k:ℕ)(st:WP.Stable 0 (a+k))(x:Fin k→ℝ)(hx:∀i,0<x i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) : ℝ :=
  (2*Real.pi^2)^(-((a:ℤ)+(k:ℤ)-3))*sourceWPIntegral F 0 a k st x hx R hR j hj f

include hF in
theorem sourceWPIntegral_eq_original (h a k:ℕ)(st:WP.Stable h (a+k))
    (x:Fin k→ℝ)(hx:∀i,0<x i)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
    sourceWPIntegral F h a k st x hx R hR j hj f=
      signedWPIntegral W0 S h a k st x hx R j f.val := by
  unfold sourceWPIntegral signedWPIntegral
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (family_value W0 S F hF _ _ st _ _ R hR j hj f)

end WP.V5.RawFibre
