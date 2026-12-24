import Papers.WP.Proof.Local.ActualCutRootWP.RootInsertion
import Papers.WP.Proof.Local.GenuineCutSupport.Integration

/-! The actual full-support root sum is the invariant child-moduli
observable for the SAME identified family. No arbitrary Fin root is assumed
Aut-invariant, and no fibre equality is a new source input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.CutRootWP
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.RootedWindows
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicCusps
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (S:ClassicalBorderedSlices W0)
  {g n r:ℕ} (D:MulticurveCutData n r) (W:ℝ)
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (hg:WP.Stable g n)
  (F:∀p:ActualPoint A hcA beta D W,PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val)
  (p:ActualPoint A hcA beta D W)
local instance sumLiftDiscrete:DiscreteTopology (chosenSourceLift (A.model g n p.1).surface).group:=
  source_lift_discrete (A.model g n p.1).surface _
local instance sumLiftFree:IsCancelSMul (chosenSourceLift (A.model g n p.1).surface).group ℍ:=
  source_lift_free (A.model g n p.1).surface _
local notation "B"=>A.model g n p.1
local notation "l"=>chosenSourceLift (A.model g n p.1).surface
local notation "s"=>p.2.val
local notation "h"=>SB.regularity g n hg p.1

include hg in
/-- One whole physical identification is consumed from the already proved
pointwise family. The finite root sum uses ALL legitimate roots. -/
theorem identified_root_sum
    (a:(actualDescriptor A hcA beta D W p).Isomorphism D)
    (hIdent:∀c,ReindexedPieceIdentification A hcA beta D W W0 S st p a c (F p (a.vertexEquiv c)))
    (M:ℕ) (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f) :
    (∑c:Fin (actualDescriptor A hcA beta D W p).components,
      if legitimateRoot (actualDescriptor A hcA beta D W p) M c then
        actualFibre R j f (actualComponentCoreGroup (B) (hcA g n p.1) h l
          (nativeTuple (B) (hcA g n p.1) l s) (nativeTuple_injective (B) (hcA g n p.1) l s)
          (nativeTuple_simple (B) (hcA g n p.1) l s) (nativeTuple_disjoint (B) (hcA g n p.1) l s) (beta p.1) c)
      else 0)=carrierObservable W0 S D st M R j f hf (decode A hcA beta D W W0 S st F p) := by
  unfold carrierObservable
  calc
    _=∑c:Fin (actualDescriptor A hcA beta D W p).components,
        if legitimateRoot D M (a.vertexEquiv c) then componentFibre W0 S D st R j f hf
          (a.vertexEquiv c) (decode A hcA beta D W W0 S st F p) else 0:=by
      apply Finset.sum_congr rfl
      intro c _hc
      by_cases hc:legitimateRoot (actualDescriptor A hcA beta D W p) M c
      · have ht:legitimateRoot D M (a.vertexEquiv c):=(legitimateRoot_transport a M c).mp hc
        rw [ite_eq_left hc,ite_eq_left ht]
        exact (componentFibre_eq_actual_component A hcA W0 S D W beta st hg p a (F p) c
          (hIdent c) R j f hf).symm
      · have ht:¬legitimateRoot D M (a.vertexEquiv c):=fun ht=>hc ((legitimateRoot_transport a M c).mpr ht)
        rw [ite_eq_right hc,ite_eq_right ht]
    _= _ := a.vertexEquiv.sum_comp (fun c:Fin D.components=>
      if legitimateRoot D M c then componentFibre W0 S D st R j f hf c
        (decode A hcA beta D W W0 S st F p) else 0)

include hg in
/-- The source NN root-complexity cutoff is free: it is internally proved
for the SAME actual cut fibre before matching the identified observable. -/
theorem actual_window_root_sum_eq_observable
    (hF:PointwiseReindexedFamily A hcA beta D W W0 S st F)
    (R:ℝ) (hR:0≤R) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f) :
    (∑'c:{c:Fin (actualDescriptor A hcA beta D W p).components//
        ∀e:Fin r,∃b:Fin 2,(actualDescriptor A hcA beta D W p).edgeVertex (e,b)=c},
      orderedRootNN (B) (hcA g n p.1) h l (beta p.1) R j f ⟨s,c⟩)=
      carrierObservable W0 S D st (NativeRootBudget.rootCap R j) R j f hf
        (decode A hcA beta D W W0 S st F p) := by
  obtain ⟨a,hIdent⟩:=hF p
  exact (actual_root_sum_eq_legitimate (B) (hcA g n p.1) h l (beta p.1) s R hR j f hf).trans
    (identified_root_sum A hcA W0 S D W beta st hg F p a hIdent _ R j f hf)

end WP.V5.CutRootWP
