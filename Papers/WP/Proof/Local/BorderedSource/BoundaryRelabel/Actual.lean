import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.Classical
import Papers.WP.Proof.Local.RawRootedFibre.Producer

/-! OWN consumer: the approved ordinary boundary map transports the actual
raw signed fibre by the PROVED frame-conjugacy law. The normal leaf contains
no fibre/integral estimate, and is produced before all radii/orders/tests. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.BoundaryRelabelProposal.Actual
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor WP.V5.RawFibre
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
/-- ONE geometric full-measure map precedes EVERY actual tuple test. -/
theorem actual_family_boundary_transport (g n:ℕ)(st:WP.Stable g n)
    (L:Fin n→ℝ)(hL:∀i,0≤L i)(sigma:Equiv.Perm (Fin n)) :
    ∃e:G.Moduli g n L≃ᵐG.Moduli g n (L∘sigma),
      MeasurePreserving e (G.wpMeasure g n L) (G.wpMeasure g n (L∘sigma)) ∧
      ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j),
        (∀Y,F g n st L hL R hR j hj f Y=
          F g n st (L∘sigma) (fun i=>hL (sigma i)) R hR j hj f (e Y)) ∧
        (∫Y,F g n st L hL R hR j hj f Y ∂G.wpMeasure g n L)=
          ∫Y,F g n st (L∘sigma) (fun i=>hL (sigma i)) R hR j hj f Y
            ∂G.wpMeasure g n (L∘sigma) := by
  obtain ⟨e,hMP,hGeom⟩:=Classical.stable_boundary_relabel W0 S g n st L hL sigma
  refine ⟨e,hMP,?_⟩
  intro R hR j hj f
  have he(Y:G.Moduli g n L):F g n st L hL R hR j hj f Y=
      F g n st (L∘sigma) (fun i=>hL (sigma i)) R hR j hj f (e Y):=by
    let q:=((S.typeSource g n st).toOriginal L hL).symm Y
    obtain ⟨rho,hrho⟩:∃rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L,
        toModuli rho=q:=Quot.exists_rep q
    have hy:((S.typeSource g n st).toOriginal L hL) (toModuli rho)=Y:=by
      rw [hrho]
      exact ((S.typeSource g n st).toOriginal L hL).apply_symm_apply Y
    let q':=((S.typeSource g n st).toOriginal (L∘sigma) (fun i=>hL (sigma i))).symm (e Y)
    obtain ⟨tau,htau⟩:∃tau:MarkedRepresentation (W0.typeData g n st).referencePeripheral (L∘sigma),
        toModuli tau=q':=Quot.exists_rep q'
    have hy':((S.typeSource g n st).toOriginal (L∘sigma) (fun i=>hL (sigma i))) (toModuli tau)=e Y:=by
      rw [htau]
      exact ((S.typeSource g n st).toOriginal (L∘sigma) (fun i=>hL (sigma i))).apply_symm_apply (e Y)
    obtain ⟨C,hC⟩:=hGeom rho tau (by rw [hy,hy'])
    calc
      F g n st L hL R hR j hj f Y=
        F g n st L hL R hR j hj f
          ((S.typeSource g n st).toOriginal L hL (toModuli rho)):=
        congrArg (F g n st L hL R hR j hj f) hy.symm
      _=signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
          R j (extendWindowTest f.val):=hF g n st L hL R hR j hj f rho
      _=signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral (L∘sigma) tau)
          R j (extendWindowTest f.val):=signedFibre_conjugacy _ _ C hC R j (extendWindowTest f.val)
      _=F g n st (L∘sigma) (fun i=>hL (sigma i)) R hR j hj f
          ((S.typeSource g n st).toOriginal (L∘sigma) (fun i=>hL (sigma i)) (toModuli tau)):=
        (hF g n st (L∘sigma) (fun i=>hL (sigma i)) R hR j hj f tau).symm
      _=F g n st (L∘sigma) (fun i=>hL (sigma i)) R hR j hj f (e Y):=
        congrArg (F g n st (L∘sigma) (fun i=>hL (sigma i)) R hR j hj f) hy'
  refine ⟨he,?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall he)]
  exact hMP.integral_comp e.measurableEmbedding _

/-- An actual family is PRODUCED, with genuine integrability on both WP
fibres. This neither assumes a fibre invariance field nor uses a default
Bochner zero to bypass the integrability obligation. -/
theorem exists_actual_family_boundary_integrals :
    ∃F:FibreFamily G,
      (∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
        (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
        (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f
          ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
          signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)(sigma:Equiv.Perm (Fin n)),
        ∃e:G.Moduli g n L≃ᵐG.Moduli g n (L∘sigma),
          MeasurePreserving e (G.wpMeasure g n L) (G.wpMeasure g n (L∘sigma)) ∧
          ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j),
            Integrable (F g n st L hL R hR j hj f) (G.wpMeasure g n L) ∧
            Integrable (F g n st (L∘sigma) (fun i=>hL (sigma i)) R hR j hj f)
              (G.wpMeasure g n (L∘sigma)) ∧
            (∀Y,F g n st L hL R hR j hj f Y=
              F g n st (L∘sigma) (fun i=>hL (sigma i)) R hR j hj f (e Y)) ∧
            (∫Y,F g n st L hL R hR j hj f Y ∂G.wpMeasure g n L)=
              ∫Y,F g n st (L∘sigma) (fun i=>hL (sigma i)) R hR j hj f Y
                ∂G.wpMeasure g n (L∘sigma) := by
  obtain ⟨F,hF,_hu⟩:=exists_unique_actual_fibre_family W0 S
  have hRep:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
      (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
      (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
      F g n st L hL R hR j hj f
        ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
        signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
          R j (extendWindowTest f.val):=fun g n st L hL R hR j hj f rho=>
    (hF.1 g n st L hL R hR j hj f rho).2.2
  refine ⟨F,hRep,?_⟩
  intro g n st L hL sigma
  obtain ⟨e,hMP,he⟩:=actual_family_boundary_transport W0 S F hRep g n st L hL sigma
  refine ⟨e,hMP,?_⟩
  intro R hR j hj f
  exact ⟨(hF.2.1 g n st L hL R hR j hj f).2,
    (hF.2.1 g n st (L∘sigma) (fun i=>hL (sigma i)) R hR j hj f).2,he R hR j hj f⟩

end WP.V5.BoundaryRelabelProposal.Actual
