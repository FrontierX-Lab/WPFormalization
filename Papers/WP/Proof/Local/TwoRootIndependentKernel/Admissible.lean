import Papers.WP.Proof.Local.TwoRootIndependentKernel.Actual
import Papers.WP.Proof.Local.TwoRootIndependentKernel.Reindex

/-! The original Euler identity and TRUE finite root caps are retained in
the actual independent kernel. Unbounded formal genus arrays are never
summed without these original conditions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v w
namespace WP.V5.Stage1.JointPositiveKernel
open WP.External WP.Critical WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PooledPair
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PositivePairSource WP.V5.CutSupport

/-- Actual finite genus conservation transports through a WHOLE cut
isomorphism, with the original ambient genus and physical edge count. -/
theorem isomorphism_euler {n r : ℕ} (D E : MulticurveCutData n r)
    (I : D.Isomorphism E) (g : ℕ)
    (hEuler : (∑v : Fin D.components,D.genus v)+r+1=g+D.components) :
    (∑v : Fin E.components,E.genus v)+r+1=g+E.components:=by
  have hs : (∑v : Fin D.components,D.genus v)=∑v : Fin E.components,E.genus v:=
    Fintype.sum_equiv I.vertexEquiv _ _ (fun v=>(I.genus_eq v).symm)
  have hc : D.components=E.components:=by
    simpa only [Fintype.card_fin] using Fintype.card_congr I.vertexEquiv
  omega

/-- Literal same-source kernel restricted by the ORIGINAL Euler equation
and the two original eligibility caps. These are normal finite data tests,
not a desired count, WP formula, bound, error or limit field. -/
def admissiblePositiveKernel {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (F : FibreFamily G) (g M : ℕ) {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (x : PositiveLengths r)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) : ℝ≥0∞:=
  if ((∑v,a.1 v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i : Fin 2,2*a.1 (selectedRoots p i)+
        ((twoRootSkeleton p e).cutData a.1 a.2).boundaryCount (selectedRoots p i)≤M+2) ∧
      (twoRootSkeleton p e).Connected then
    independentPositiveKernel F p a e x R S hR hS j k hj hk f q
  else 0

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀(g n : ℕ)(st : WP.Stable g n)(L : Fin n→ℝ)(hL : ∀i,0≤L i)
    (R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j)(f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

include hF in
/-- The actual eligible pieceWP pair is the SAME independent admissible
kernel. Both finite root caps and full Euler are proved in the consumer. -/
theorem actual_eligible_product_eq_admissible_kernel {n r k1 k2 : ℕ}
    (D : MulticurveCutData n r) (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (hConn : D.ConnectedWithin Finset.univ)
    (g M : ℕ) (hEuler : (∑v : Fin D.components,D.genus v)+r+1=g+D.components)
    (rho : Fin 2→Fin D.components) (he : WP.V5.Stage1.PairCutCover.Eligible D M rho)
    (p : SlotPattern (k1+k2)) (N0 : NormalMatching D (rho 0) (rho 1) p)
    (x : PositiveLengths r) (R S : ℝ) (hR : 0≤R) (hS : 0≤S)
    (j k : ℕ) (hj : 0<j) (hk : 0<k) (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∫⁻Y : PieceTuple (G:=G) D x.val,
      componentFibre W0 S0 D st R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal (rho 0) ⟨x,Y⟩*
      componentFibre W0 S0 D st S k (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
        (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (rho 1) ⟨x,Y⟩
        ∂pieceWP (G:=G) D x.val)=
      admissiblePositiveKernel F g M p
        (completeAllocationMatchingEquiv D (rho 0) (rho 1) p N0).1
        (completeAllocationMatchingEquiv D (rho 0) (rho 1) p N0).2.1
        x R S hR hS j k hj hk f q:=by
  let N:=completeAllocationMatchingEquiv D (rho 0) (rho 1) p N0
  let E:=(twoRootSkeleton p N.2.1).cutData N.1.1 N.1.2
  have hge:=isomorphism_euler D E N.2.2.val g hEuler
  have hcap : ∀i,2*D.genus ((fun i : Fin 2=>if i=0 then rho 0 else rho 1) i)+
      D.boundaryCount ((fun i : Fin 2=>if i=0 then rho 0 else rho 1) i)≤M+2:=by
    intro i
    fin_cases i
    · exact he.2.1 0
    · exact he.2.1 1
  have hce:=rooted_matching_type_cap D E
    (fun i : Fin 2=>if i=0 then rho 0 else rho 1) (selectedRoots p) N.2.2 M hcap
  have hCon : (twoRootSkeleton p N.2.1).Connected:=by
    have ht:=N.2.2.val.connectedWithin Finset.univ hConn
    have hE : E.ConnectedWithin Finset.univ:=by
      simpa [MulticurveCutData.Isomorphism.vertices] using ht
    dsimp only [E,CutSkeleton.Connected,CutSkeleton.emptyCuspData,CutSkeleton.cutData,
      MulticurveCutData.ConnectedWithin,MulticurveCutData.AdjacentWithin] at hE ⊢
    exact hE
  have hAd : ((∑v,N.1.1 v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i : Fin 2,2*N.1.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤M+2) ∧
        (twoRootSkeleton p N.2.1).Connected:=⟨hge,hce,hCon⟩
  dsimp only [E,N] at hAd
  rw [admissiblePositiveKernel,ite_eq_left hAd]
  exact actual_positive_product_eq_independent_kernel W0 S0 F hF D st
    (rho 0) (rho 1) p N0 x R S hR hS j k hj hk f q

end WP.V5.Stage1.JointPositiveKernel
