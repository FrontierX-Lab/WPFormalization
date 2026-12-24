import Papers.WP.Proof.Local.TwoRootSignedProduct.PairSum
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.CuspFirst

/-! Exact two source I_f factors on the SAME actual cut length vector.
The ONE family is produced before all descriptors, root labels and tests;
its original raw holonomy identity is retained in the conclusion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairSigned
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.RawFibre WP.V5.SignedWP
open WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary WP.V5.BoundaryRelabelProposal.Actual
open WP.V5.CutSupport WP.V5.GenuineChildCut WP.V5.ActualSupportFunctor
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)

/-- Source cusp-first stability follows from the actual full boundary
bijection, with EVERY halfside retained. It is not a new root assumption. -/
theorem stable_cusp_first {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
    (lab : Fin k≃CarrierSide D c) (st : WP.Stable (D.genus c) (D.boundaryCount c)) :
    WP.Stable (D.genus c) (cuspCount D c+k):=by
  have hsize : cuspCount D c+k=D.boundaryCount c:=by
    simpa only [Fintype.card_fin] using Fintype.card_congr (cuspFirstOrdering D c lab)
  simpa only [hsize] using st

variable (F : FibreFamily G)
  (hF : ∀(g n : ℕ)(st : WP.Stable g n)(L : Fin n→ℝ)(hL : ∀i,0≤L i)
    (R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j)(f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

include hF in
/-- Original complete boundary order to original cusp-first I_f, by the
existing actual stable-boundary transport, on an arbitrary actual child. -/
theorem actual_signedRootIntegral_eq_source {n r k : ℕ} (D : MulticurveCutData n r)
    (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (c : Fin D.components)
    (lab : Fin k≃CarrierSide D c) (x : PositiveLengths r)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j) :
    signedRootIntegral W0 S0 D st R j f.val x c=
      sourceWPIntegral F (D.genus c) (cuspCount D c) k (stable_cusp_first D c lab (st c))
        (fun i=>x.val (edgeOf D c lab i)) (fun i=>x.property (edgeOf D c lab i)) R hR j hj f:=by
  have he : signedRootIntegral W0 S0 D st R j f.val x c=
      ∫Y,F (D.genus c) (D.boundaryCount c) (st c) (D.boundaryLengths x.val c)
        (actual_boundary_lengths_nonneg D c x.val (fun e=>(x.property e).le)) R hR j hj f Y
        ∂G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c):=by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun Y=>(family_value W0 S0 F hF _ _ (st c) _ _ R hR j hj f Y).symm)
  exact he.trans (actual_component_WP_integral_eq_source W0 S0 F hF D c lab (st c)
    (stable_cusp_first D c lab (st c)) x.val x.property R hR j hj f)

include hF in
/-- Actual Bochner-integrable two-child WP product equals two literal
source I_f functionals and all remaining WP masses. Shared seams retain ONE
physical x variable; this is not outer-length independence or a variance limit. -/
theorem actual_two_source_root_integrals {n r k1 k2 : ℕ} (D : MulticurveCutData n r)
    (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (c d : Fin D.components) (hcd : c≠d)
    (labc : Fin k1≃CarrierSide D c) (labd : Fin k2≃CarrierSide D d) (x : PositiveLengths r)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    Integrable (fun Y : PieceTuple (G:=G) D x.val=>
      signedCoordinate W0 S0 D st R j f.val x c (Y c)*
        signedCoordinate W0 S0 D st S k q.val x d (Y d)) (pieceWP (G:=G) D x.val) ∧
    (∫Y : PieceTuple (G:=G) D x.val,
      signedCoordinate W0 S0 D st R j f.val x c (Y c)*
        signedCoordinate W0 S0 D st S k q.val x d (Y d) ∂pieceWP (G:=G) D x.val)=
      (∏v∈(Finset.univ.erase c).erase d,
        (G.wpMeasure (D.genus v) (D.boundaryCount v) (D.boundaryLengths x.val v) univ).toReal)*
        sourceWPIntegral F (D.genus c) (cuspCount D c) k1 (stable_cusp_first D c labc (st c))
          (fun i=>x.val (edgeOf D c labc i)) (fun i=>x.property (edgeOf D c labc i)) R hR j hj f*
        sourceWPIntegral F (D.genus d) (cuspCount D d) k2 (stable_cusp_first D d labd (st d))
          (fun i=>x.val (edgeOf D d labd i)) (fun i=>x.property (edgeOf D d labd i)) S hS k hk q:=by
  have hp:=actual_two_signed_component_WP_product W0 S0 D st R S hR hS j k f q x c d hcd
  rw [actual_signedRootIntegral_eq_source W0 S0 F hF D st c labc x R hR j hj f,
    actual_signedRootIntegral_eq_source W0 S0 F hF D st d labd x S hS k hk q] at hp
  exact hp

/-- ONE original actual family exists BEFORE all descriptors, roots,
physical-slot bijections, positive orders and bounded signed tests. No
unproved family or two-root formula is added to a source structure. -/
theorem exists_actual_two_source_root_integrals :
    ∃F : FibreFamily G,
      (∀(g n : ℕ)(st : WP.Stable g n)(L : Fin n→ℝ)(hL : ∀i,0≤L i)
        (R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j)(f : BorelWindowTest R j)
        (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
          signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀(n r k1 k2 : ℕ)(D : MulticurveCutData n r)
        (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (c d : Fin D.components),c≠d→
        ∀(labc : Fin k1≃CarrierSide D c)(labd : Fin k2≃CarrierSide D d)(x : PositiveLengths r)
          (R S : ℝ)(hR : 0≤R)(hS : 0≤S)(j k : ℕ)(hj : 0<j)(hk : 0<k)
          (f : BorelWindowTest R j)(q : BorelWindowTest S k),
        Integrable (fun Y : PieceTuple (G:=G) D x.val=>
          signedCoordinate W0 S0 D st R j f.val x c (Y c)*
            signedCoordinate W0 S0 D st S k q.val x d (Y d)) (pieceWP (G:=G) D x.val) ∧
        (∫Y : PieceTuple (G:=G) D x.val,
          signedCoordinate W0 S0 D st R j f.val x c (Y c)*
            signedCoordinate W0 S0 D st S k q.val x d (Y d) ∂pieceWP (G:=G) D x.val)=
          (∏v∈(Finset.univ.erase c).erase d,
            (G.wpMeasure (D.genus v) (D.boundaryCount v) (D.boundaryLengths x.val v) univ).toReal)*
            sourceWPIntegral F (D.genus c) (cuspCount D c) k1 (stable_cusp_first D c labc (st c))
              (fun i=>x.val (edgeOf D c labc i)) (fun i=>x.property (edgeOf D c labc i)) R hR j hj f*
            sourceWPIntegral F (D.genus d) (cuspCount D d) k2 (stable_cusp_first D d labd (st d))
              (fun i=>x.val (edgeOf D d labd i)) (fun i=>x.property (edgeOf D d labd i)) S hS k hk q:=by
  obtain ⟨F,hActual,_hUnique⟩:=exists_unique_actual_fibre_family W0 S0
  have hRep:=fun g n st L hL R hR j hj f rho=>(hActual.1 g n st L hL R hR j hj f rho).2.2
  refine ⟨F,hRep,?_⟩
  intro n r k1 k2 D st c d hcd labc labd x R S hR hS j k hj hk f q
  exact actual_two_source_root_integrals W0 S0 F hRep D st c d hcd labc labd x R S hR hS j k hj hk f q

end WP.V5.Stage1.PairSigned
