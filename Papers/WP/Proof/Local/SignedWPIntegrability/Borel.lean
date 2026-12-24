import Papers.WP.Proof.Local.SignedWPIntegrability.Family
import Papers.WP.Proof.Local.ActualSignedFibre.WP
import Papers.WP.Proof.Local.ActualSupportFunctor.RegularityBorel

/-! Borel descent for the ORIGINAL signed quotient function. The original
quotient topology/Borel sigma algebra and all fixed zero-pattern faces remain
unchanged. The two approved normal Fricke regularity proofs are inherited. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
universe u v w
namespace WP.V5.SignedWP
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.Local.TupleIntegral WP.V5.Local.WordLines
open WP.V5.ActualCutFibres WP.V5.ActualSupportFunctor WP.V5.ActualSupportRegularity
open WP.V5.ActualSignedFibre WP.V5.Stage1

/-- Fixed physical-length restriction of the existing actual NN Borel
functor, including mixed and all-zero faces. No new quotient sigma. -/
theorem measurable_fixed_actual_scalar {Q : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem Q.val n) (L : Fin n→ℝ) (hL : ∀ i, 0≤L i)
    (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f) :
    @Measurable (BorderedWP.Moduli P L) ℝ≥0∞ (borel (BorderedWP.Moduli P L)) inferInstance
      (moduliScalar P (actualFibre R j f) (actualFibre_conjugacy R j f hf) L) := by
  let Z : Set (Fin n):={i | L i=0}
  let LF : LengthFace n Z:=⟨L,by
    intro i
    refine ⟨fun hi=>hi,fun hi=>lt_of_le_of_ne (hL i) (Ne.symm hi)⟩⟩
  have hm:=(measurable_totalActualFibre P R j f hf Z).comp (measurable_moduliSlice P LF)
  have he : (fun X : BorderedWP.Moduli P L=>totalActualFibre P R j f hf Z (moduliSlice P LF X))=
      moduliScalar P (actualFibre R j f) (actualFibre_conjugacy R j f hf) L :=
    funext (totalActualFibre_moduliSlice P R j f hf LF)
  rw [←he]
  exact hm

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {g n : ℕ} {hs : WP.Stable g n} (S : ClassicalWPTypeSource B g n hs)

/-- Exact original signed quotient equals its TWO actual NN quotient
integrals; represented-family finiteness is proved rather than assumed. -/
theorem signedModuliFibre_eq_parts (L : Fin n→ℝ) (R : ℝ) (hR : 0≤R)
    (j : ℕ) (f : WindowTuple R j→ℝ) (hf : Measurable f)
    (K : ℝ) (hK : 0≤K) (hfK : ∀ a, |f a|≤K) (X : BorderedWP.Moduli S.referencePeripheral L) :
    signedModuliFibre S.referencePeripheral L R j (extendWindowTest f) X=
      (moduliScalar S.referencePeripheral
        (actualFibre R j (fun a=>ENNReal.ofReal (extendWindowTest f a)))
        (actualFibre_conjugacy R j _ (measurable_extendWindowTest f hf).ennreal_ofReal) L X).toReal-
      (moduliScalar S.referencePeripheral
        (actualFibre R j (fun a=>ENNReal.ofReal (-extendWindowTest f a)))
        (actualFibre_conjugacy R j _ (measurable_extendWindowTest f hf).neg.ennreal_ofReal) L X).toReal := by
  refine Quot.inductionOn X ?_
  intro rho
  exact (represented_window_signed_parts S R hR L rho j f hf K hK hfK).2.2.2.2

/-- The ORIGINAL signed quotient is genuinely Borel on every original
nonnegative physical boundary vector, with all orders and bounded window tests. -/
theorem measurable_signedModuliFibre (L : Fin n→ℝ) (hL : ∀ i, 0≤L i)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (f : WindowTuple R j→ℝ) (hf : Measurable f)
    (K : ℝ) (hK : 0≤K) (hfK : ∀ a, |f a|≤K) :
    @Measurable (BorderedWP.Moduli S.referencePeripheral L) ℝ
      (borel (BorderedWP.Moduli S.referencePeripheral L)) inferInstance
      (signedModuliFibre S.referencePeripheral L R j (extendWindowTest f)) := by
  have hp:=measurable_fixed_actual_scalar S.referencePeripheral L hL R j
    (fun a=>ENNReal.ofReal (extendWindowTest f a)) (measurable_extendWindowTest f hf).ennreal_ofReal
  have hn:=measurable_fixed_actual_scalar S.referencePeripheral L hL R j
    (fun a=>ENNReal.ofReal (-extendWindowTest f a)) (measurable_extendWindowTest f hf).neg.ennreal_ofReal
  have he:=funext (signedModuliFibre_eq_parts S L R hR j f hf K hK hfK)
  rw [he]
  exact hp.ennreal_toReal.sub hn.ennreal_toReal
end WP.V5.SignedWP
