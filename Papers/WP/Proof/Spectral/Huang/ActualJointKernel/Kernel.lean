import Papers.WP.Proof.Spectral.Huang.ActualJointKernel.Covariance
import Papers.WP.Proof.Local.TwoRootIndependentKernel.Coverage
import Papers.WP.Proof.Local.TwoRootSlots.Exterior

/-! The actual all-repetition AH weight on ONE independent two-root cut.
The only guards are actual stability, original Euler, root complexity and
connectivity. No tuple fibre, expectation or asymptotic is a data field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHJointKernel
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PositivePairSource

/-- FULL physical volume occurs once, with the two actual normalized AH
averages on their own labelled components of the SAME cut. -/
def independentOrbitalKernel {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    (M:HuangBorderedModuliFamily.{u,v,w} G) {n r k1 k2:ℕ}
    (p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (x:PositiveLengths r)
    (f q:ℝ→ℝ) (T S:ℝ):ℝ≥0∞:=
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  if st:∀v,WP.Stable (E.genus v) (E.boundaryCount v) then
    ENNReal.ofReal (E.volumeProduct G x.val*
      rootAverage M E st (selectedRoots p 0) x f T*
      rootAverage M E st (selectedRoots p 1) x q S)
  else 0

/-- Actual finite conservation tests, retaining every original labelled
cusp and genus allocation, both root colours and shared seams. -/
def admissibleOrbitalKernel {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    (M:HuangBorderedModuliFamily.{u,v,w} G) (g m:ℕ) {n r k1 k2:ℕ}
    (p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (x:PositiveLengths r)
    (f q:ℝ→ℝ) (T S:ℝ):ℝ≥0∞:=
  if ((∑v,a.1 v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i:Fin 2,2*a.1 (selectedRoots p i)+
        ((twoRootSkeleton p e).cutData a.1 a.2).boundaryCount (selectedRoots p i)≤ m+2) ∧
      (twoRootSkeleton p e).Connected then
    independentOrbitalKernel M p a e x f q T S
  else 0

/-- A complete physical catalogue at either root is nonempty because
the actual connected cut has the other, distinct root. -/
theorem root_lab_pos {n r k:ℕ} (D:MulticurveCutData n r)
    (hc:D.ConnectedWithin Finset.univ) (c d:Fin D.components) (hd:d≠c)
    (lab:Fin k≃CarrierSide D c):1≤k:=by
  obtain ⟨s,_⟩:=WP.V5.Stage1.PairSlots.connected_distinct_root_has_exterior D hc c d hd
  have h:=(lab.symm s).isLt
  omega

/-- The actual TWO-root AH weight equals the independent actual AH
kernel through its WHOLE matching. This proves the observable dictionary;
it does not identify AH with a tuple I_f. -/
theorem actual_pair_weight_eq_admissible
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M) {n r k1 k2:ℕ}
    (D:MulticurveCutData n r) (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (hConn:D.ConnectedWithin Finset.univ) (g m:ℕ)
    (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
    (roots:Fin 2→Fin D.components) (he:WP.V5.Stage1.PairCutCover.Eligible D m roots)
    (p:SlotPattern (k1+k2)) (N0:NormalMatching D (roots 0) (roots 1) p)
    (x:PositiveLengths r) (f q:ℝ→ℝ) (T S B C:ℝ)
    (hf:HuangTest f T B) (hq:HuangTest q S C):
    ENNReal.ofReal (D.volumeProduct G x.val*rootAverage M D st (roots 0) x f T*
      rootAverage M D st (roots 1) x q S)=
    admissibleOrbitalKernel M g m p
      (completeAllocationMatchingEquiv D (roots 0) (roots 1) p N0).1
      (completeAllocationMatchingEquiv D (roots 0) (roots 1) p N0).2.1 x f q T S:=by
  let J:=completeAllocationMatchingEquiv D (roots 0) (roots 1) p N0
  let E:=(twoRootSkeleton p J.2.1).cutData J.1.1 J.1.2
  let I:D.Isomorphism E:=J.2.2.val
  have hr0:I.vertexEquiv (roots 0)=selectedRoots p 0:=J.2.2.property 0
  have hr1:I.vertexEquiv (roots 1)=selectedRoots p 1:=J.2.2.property 1
  have hcd:roots 0≠roots 1:=fun hh=>(by decide:(0:Fin 2)≠1) (he.1 hh)
  let L0:Fin (Fintype.card (CarrierSide D (roots 0)))≃CarrierSide D (roots 0):=
    (Fintype.equivFin _).symm
  let L1:Fin (Fintype.card (CarrierSide D (roots 1)))≃CarrierSide D (roots 1):=
    (Fintype.equivFin _).symm
  have hk0:=root_lab_pos D hConn (roots 0) (roots 1) hcd.symm L0
  have hk1:=root_lab_pos D hConn (roots 1) (roots 0) hcd L1
  have hw:=isomorphism_pair_weight W0 Slices M N I st (roots 0) (roots 1)
    _ _ L0 L1 hk0 hk1 x f q T S B C hf hq
  rw [hr0,hr1] at hw
  have hst:=I.stable st
  have hge:=isomorphism_euler D E I g hEuler
  have hcap:∀i,2*D.genus ((fun i:Fin 2=>if i=0 then roots 0 else roots 1) i)+
      D.boundaryCount ((fun i:Fin 2=>if i=0 then roots 0 else roots 1) i)≤ m+2:=by
    intro i
    fin_cases i
    · exact he.2.1 0
    · exact he.2.1 1
  have hce:=rooted_matching_type_cap D E
    (fun i:Fin 2=>if i=0 then roots 0 else roots 1) (selectedRoots p) J.2.2 m hcap
  have hCon:(twoRootSkeleton p J.2.1).Connected:=by
    have ht:=I.connectedWithin Finset.univ hConn
    have hE:E.ConnectedWithin Finset.univ:=by
      simpa [MulticurveCutData.Isomorphism.vertices] using ht
    dsimp only [E,CutSkeleton.Connected,CutSkeleton.emptyCuspData,CutSkeleton.cutData,
      MulticurveCutData.ConnectedWithin,MulticurveCutData.AdjacentWithin] at hE ⊢
    exact hE
  have hAd:((∑v,J.1.1 v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i:Fin 2,2*J.1.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤ m+2) ∧
      (twoRootSkeleton p J.2.1).Connected:=⟨hge,hce,hCon⟩
  change _=admissibleOrbitalKernel M g m p J.1 J.2.1 x f q T S
  dsimp only [E] at hst hAd
  rw [admissibleOrbitalKernel,ite_eq_left hAd,independentOrbitalKernel,dite_eq_left hst]
  exact congrArg ENNReal.ofReal hw

end WP.V5.AHJointKernel
