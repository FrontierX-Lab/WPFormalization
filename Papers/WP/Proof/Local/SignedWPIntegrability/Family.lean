import Papers.WP.Proof.Local.SignedWPIntegrability.Parts

/-! Produced absolute integrability on every actual represented source core.
No finite absolute integral, boundary catalogue, or error bound is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v w
namespace WP.V5.SignedWP
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.CoreMarking
open WP.V5.Local.WordLines WP.V5.Local.FGIntrinsicFiber WP.V5.Local.TupleIntegral
open WP.V5.ActualCutFibres WP.V5.ActualSupportFunctor WP.V5.ActualSignedFibre WP.V5.Stage1

local instance (Gamma : SurfaceGroup) : IsCancelSMul Gamma.val.group ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma.val.group Gamma.property.2

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {g n : ℕ} {hs : WP.Stable g n} (S : ClassicalWPTypeSource B g n hs)

/-- SAME actual group, full frame law, every order including zero, and the
original bounded Borel window test. Absolute NN finiteness is PRODUCED. -/
theorem represented_window_absolute_finite (R : ℝ) (hR : 0≤R)
    (L : Fin n→ℝ) (rho : MarkedRepresentation S.referencePeripheral L)
    (j : ℕ) (f : WindowTuple R j→ℝ) (hf : Measurable f)
    (K : ℝ) (hK : 0≤K) (hfK : ∀ a, |f a|≤K) :
    actualFibre R j (fun a=>ENNReal.ofReal |extendWindowTest f a|)
      (representedCoreGroup S.referencePeripheral L rho)≠⊤ := by
  obtain ⟨M,hM⟩:=uniform_fg_nonnegative_bound R hR
  let Gamma:=representedCoreGroup S.referencePeripheral L rho
  obtain ⟨hfg,hnc,hcal⟩:=WP.V5.Local.WeilPetersson.Classical.labelled_fricke_core_metric S L rho
  let l:=CoherentLift.classicalLift Gamma.val.val.group Gamma.val.property.2
  obtain ⟨_harea,beta,_label,_hslots⟩:=hcal l
  have hfgG : Gamma.val.val.group.FG:=hfg
  have hncG : ¬IsCyclic Gamma.val.val.group:=hnc
  let betaG : BoundarySystem Gamma.val (Fintype.card {i : Fin n // 0<L i}):=beta
  have hbound:=hM Gamma.val l hfgG hncG _ betaG j
    (fun a=>ENNReal.ofReal |extendWindowTest f a|) (ENNReal.ofReal K)
    (fun a=> ENNReal.ofReal_le_ofReal (by
      simpa only [Real.norm_eq_abs] using extendWindowTest_bound f K hK
        (fun t=>by simpa only [Real.norm_eq_abs] using hfK t) a))
  have hfinite : (M : ℝ≥0∞)^j*ENNReal.ofReal K*
      ((FGCore.coreSurface Gamma.val.val.group l hfgG hncG).area univ+
        ENNReal.ofReal ((∑ i, betaG.lengths i)*Real.sinh (R/2)))≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
      (ENNReal.add_ne_top.mpr ⟨(FGCore.coreSurface Gamma.val.val.group l hfgG hncG).finite_area,
        ENNReal.ofReal_ne_top⟩)
  rw [actualFibre_eq_canonical_native Gamma l hfgG hncG R j _
    (measurable_extendWindowTest f hf).abs.ennreal_ofReal]
  exact ne_top_of_le_ne_top hfinite hbound

/-- Actual integrability and literal NN positive/negative decomposition,
with all finiteness obligations discharged internally on the original family. -/
theorem represented_window_signed_parts (R : ℝ) (hR : 0≤R)
    (L : Fin n→ℝ) (rho : MarkedRepresentation S.referencePeripheral L)
    (j : ℕ) (f : WindowTuple R j→ℝ) (hf : Measurable f)
    (K : ℝ) (hK : 0≤K) (hfK : ∀ a, |f a|≤K) :
    let Gamma:=representedCoreGroup S.referencePeripheral L rho
    actualFibre R j (fun a=>ENNReal.ofReal |extendWindowTest f a|) Gamma≠⊤ ∧
    actualFibre R j (fun a=>ENNReal.ofReal (extendWindowTest f a)) Gamma≠⊤ ∧
    actualFibre R j (fun a=>ENNReal.ofReal (-extendWindowTest f a)) Gamma≠⊤ ∧
    Integrable (signedFrameValue Gamma R j (extendWindowTest f)) (frameMeasure Gamma.val) ∧
    signedFibre Gamma R j (extendWindowTest f)=
      (actualFibre R j (fun a=>ENNReal.ofReal (extendWindowTest f a)) Gamma).toReal-
      (actualFibre R j (fun a=>ENNReal.ofReal (-extendWindowTest f a)) Gamma).toReal := by
  have ha:=represented_window_absolute_finite S R hR L rho j f hf K hK hfK
  exact ⟨ha,actual_signed_parts _ R j _ (measurable_extendWindowTest f hf) ha⟩
end WP.V5.SignedWP
