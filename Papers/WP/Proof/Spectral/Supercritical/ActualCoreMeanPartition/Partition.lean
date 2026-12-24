import Papers.WP.Proof.Spectral.Supercritical.ActualCoreMean.Restriction
import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeMassPartition.Components

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.ActualCoreMeanPartition
open WP.RandomGeometry WP.Critical WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.OriginalNativeMassPartition
open Set MeasureTheory WP.V5.Stage1.FermiCollar WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,z} G H)(AC:AmbientCurveCompatibility A T)
    {g n k:ℕ}(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
    (kappa:Fin k→ H.Primitive g n X)(ho:T.orbitMem o X kappa)
    (l:SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B"=>A.model g n X
local notation "hc"=>AC.complete_domain g n X
local instance corePartitionDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance corePartitionFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)




/-- The SAME original caller family partitions integrals of EVERY actual
measurable nonnegative observable on the literal trimming mask. This is
a measure identity, not an inference from equality of total areas. -/
theorem original_native_masked_lintegral_partition
    (C0 : CutComponentRealization A T o X kappa ho)
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(C0.piece c).point '' intrinsicInterior (C0.piece c).model)
    (b : ℝ) (hb : ∀c∈F,Classes.length l.group c<b)
    (f : OrbitSurface l.group → ℝ≥0∞) (hf : Measurable f) :
    (∑c : Fin (T.cut o).components,∫⁻ x,f (closedPieceAmbientMap l.group F (p c) x)
      ∂nativeMaskedMeasure A T AC o X kappa l p b c)=
        ∫⁻ y in actualTrimmedAmbient l.group F b,f y ∂OrbitSurface.area l.group := by
  let K:=actualTrimmedAmbient l.group F b
  let e:=originalNativeComponentsEquiv A T AC o X kappa ho l C0 p hp hY
  let Omega:=fun c : Fin (T.cut o).components=>ambientComponentImage l.group F (p c)∩K
  have hK : MeasurableSet K:=actualTrimmedAmbient_measurable l.group F b
  have hm (c : Fin (T.cut o).components) :
      (∫⁻ x,f (closedPieceAmbientMap l.group F (p c) x)
        ∂nativeMaskedMeasure A T AC o X kappa l p b c)=
          ∫⁻ y in Omega c,f y ∂OrbitSurface.area l.group := by
    have hh:=(actual_closed_cut_measurePreserving l.group F (p c) (hp c)).setLIntegral_comp_preimage hK hf
    rw [Measure.restrict_restrict hK] at hh
    simpa only [nativeMaskedMeasure,Omega,inter_comm] using hh
  have hfactory (c : Fin (T.cut o).components) :
      ambientComponentImage l.group F (p c)=componentImage l.group F (e c) :=
    MarkedCut.factory_image_eq l.group F (p c) (hp c)
  have hcover : (⋃c : Fin (T.cut o).components,Omega c)=K := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨c,hmem⟩:=mem_iUnion.mp hx
      exact hmem.2
    · intro x hx
      have hcomp:=actual_trimmed_ambient_subset_cut_complement l.group F b hb hx
      rw [←componentImages_cover l.group F] at hcomp
      obtain ⟨v,hv⟩:=mem_iUnion.mp hcomp
      refine mem_iUnion.mpr ⟨e.symm v,?_,hx⟩
      rw [hfactory]
      simpa only [Equiv.apply_symm_apply] using hv
  have hd : Pairwise (fun c d=>Disjoint (Omega c) (Omega d)) := by
    intro c d hcd
    dsimp only [Omega]
    rw [hfactory,hfactory]
    exact (componentImages_disjoint l.group F (e.injective.ne hcd)).mono inter_subset_left inter_subset_left
  have hmeas (c : Fin (T.cut o).components) : MeasurableSet (Omega c) :=
    (ambientComponentImage_open l.group F (p c)).measurableSet.inter hK
  calc
    _=∑c : Fin (T.cut o).components,∫⁻ y in Omega c,f y ∂OrbitSurface.area l.group :=
      Finset.sum_congr rfl (fun c _=>hm c)
    _=∑'c : Fin (T.cut o).components,∫⁻ y in Omega c,f y ∂OrbitSurface.area l.group := (tsum_fintype _).symm
    _=∫⁻ y in ⋃c : Fin (T.cut o).components,Omega c,f y ∂OrbitSurface.area l.group :=
      (lintegral_iUnion hmeas hd f).symm
    _=_ := by rw [hcover]

end WP.V5.Stage1.ActualCoreMeanPartition
