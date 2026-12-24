import Papers.WP.Proof.Local.RawRootedFibre.Objects

/-! ONE genuine actual function family, uniquely pinned by EVERY raw
holonomy representative. The old chosen marking-quotient function is only
a proof witness. No value, bound or integrability is a new input field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.RawFibre
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor WP.V5.SignedWP

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
  {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)

/-- Full representative identity, actual frame absolute integrability,
fixed-source Borel/WP integrability and ONE universal M_R are CONCLUSIONS.
The family is chosen before all physical vectors, orders and bounded tests. -/
theorem exists_unique_actual_fibre_family :
    ∃!F:FibreFamily G,
      (∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
        (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
        (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        let Gamma:=representedCoreGroup (W0.typeData g n st).referencePeripheral L rho
        actualFibre R j (fun a=>ENNReal.ofReal |extendWindowTest f.val a|) Gamma≠⊤ ∧
        Integrable (signedFrameValue Gamma R j (extendWindowTest f.val)) (frameMeasure Gamma.val) ∧
        F g n st L hL R hR j hj f
          ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
          signedFibre Gamma R j (extendWindowTest f.val)) ∧
      (∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
        (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j),
        Measurable (F g n st L hL R hR j hj f) ∧
        Integrable (F g n st L hL R hR j hj f) (G.wpMeasure g n L)) ∧
      (∀(R:ℝ)(hR:0≤R),∃M:ℕ,
        ∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
          (j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(C:ℝ),0≤C→(∀a,|f.val a|≤C)→
          ∀Y:G.Moduli g n L,|F g n st L hL R hR j hj f Y|≤
            (M:ℝ)^j*C*(2*Real.pi*(2*(g:ℝ)+(n:ℝ)-2)+
              (∑i:Fin n,L i)*Real.sinh (R/2))) := by
  let F:FibreFamily G:=fun g n st L hL R _hR j _hj f=>
    sameGSignedFibre (W0.typeData g n st) (S.typeSource g n st) L hL R j (extendWindowTest f.val)
  have hRep:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
      (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
      (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
      F g n st L hL R hR j hj f
        ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
        signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
          R j (extendWindowTest f.val):=by
    intro g n st L hL R hR j hj f rho
    exact (sameGSignedFibre_toOriginal (W0.typeData g n st) (S.typeSource g n st)
      L hL R j (extendWindowTest f.val) (toModuli rho)).trans
      (signedModuliFibre_toModuli _ L R j (extendWindowTest f.val) rho)
  refine ⟨F,⟨?_,?_,?_⟩,?_⟩
  · intro g n st L hL R hR j hj f rho
    obtain ⟨C,hC,hfC⟩:=f.property.2
    have hparts:=represented_window_signed_parts (W0.typeData g n st) R hR L rho j f.val
      f.property.1 C hC hfC
    exact ⟨hparts.1,hparts.2.2.2.1,hRep g n st L hL R hR j hj f rho⟩
  · intro g n st L hL R hR j hj f
    obtain ⟨C,hC,hfC⟩:=f.property.2
    exact ⟨measurable_sameGSignedFibre (W0.typeData g n st) (S.typeSource g n st)
      L hL R hR j f.val f.property.1 C hC hfC,
      integrable_sameGSignedFibre (W0.typeData g n st) (S.typeSource g n st)
        L hL R hR j f.val f.property.1 C hC hfC⟩
  · intro R hR
    obtain ⟨M,hM⟩:=uniform_sameG_window_bound R hR
    refine ⟨M,?_⟩
    intro g n st L hL j hj f C hC hfC Y
    exact hM P G H A hc SB g n st (W0.typeData g n st) (S.typeSource g n st)
      L hL j f.val f.property.1 C hC hfC Y
  · intro K hK
    exact family_ext W0 S K F (fun g n st L hL R hR j hj f rho=>
      (hK.1 g n st L hL R hR j hj f rho).2.2) hRep

end WP.V5.RawFibre
