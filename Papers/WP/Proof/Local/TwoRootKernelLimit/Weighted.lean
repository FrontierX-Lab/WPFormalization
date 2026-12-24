import Papers.WP.Proof.Local.TwoRootKernelLimit.Numeric
import Papers.WP.Proof.Local.TwoRootKernelLimit.Ratios

/-! Actual original catalogue bound at fixed two root-degrees. It uses
ONE true cut classification/index normalization, not a coarse orbit count. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology
namespace WP.V5.Stage1.PairKernelLimit
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.JointPositiveKernel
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

open WP.V5.Stage1.PairFunctional WP.V5.Spectral WP.V5.GenuineChildCut
open WP.V5.Stage1.PairSourceWeight WP.V5.CutEdgeReindex WP.V5.Stage1.PairKernelUpper
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.LeadingLimit WP.V5.Stage1.RootedGenus
include hF in
/-- The TWO actual source ratios are controlled on the FULL common
physical box. The same edge may occur at both roots; no independent
coordinate or volume positivity is assumed at this stage. -/
theorem actual_pair_ratio_product_bounded {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (h d : Fin (Fintype.card (Vertex p)+1)→ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (B : ℕ) (cap0 : 2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤B)
    (cap1 : 2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤B)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) (W : ℝ) (hW : 0≤W) :
    ∃C : ℝ,0≤C ∧ ∀x∈physicalBox (Fintype.card (SlotPattern.Edge p)) W,
      (let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
       let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
       ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
         L0.val L0.property R hR j hj (positiveTest f)/
           wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
             (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val))*
       ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
         L1.val L1.property S hS k hk (positiveTest q)/
           wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
             (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val)))≤ENNReal.ofReal C:=by
  obtain ⟨K0,hK0,hfK⟩:=(positiveTest f).property.2
  obtain ⟨K1,hK1,hqK⟩:=(positiveTest q).property.2
  obtain ⟨C0,hC0,hB0⟩:=uniform_actual_source_ratio_bound W0 S0 F hF R hR j hj B W hW
  obtain ⟨C1,hC1,hB1⟩:=uniform_actual_source_ratio_bound W0 S0 F hF S hS k hk B W hW
  refine ⟨(C0*K0)*(C1*K1),mul_nonneg (mul_nonneg hC0 hK0) (mul_nonneg hC1 hK1),?_⟩
  intro x hx
  have hL0 : ∀i,(firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)).val i≤W:=by
    intro i
    change p.slotLengths (fun e=>x.val (edgeLab p e)) (Fin.castAdd k2 i)≤W
    rw [source_slot_length p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i)]
    exact hx _
  have hL1 : ∀i,(secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)).val i≤W:=by
    intro i
    change p.slotLengths (fun e=>x.val (edgeLab p e)) (Fin.natAdd k1 i)≤W
    rw [source_slot_length p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i)]
    exact hx _
  have hb0:=hB0 _ _ _ st0 cap0 _ (firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)).property hL0 (positiveTest f) K0 hK0 hfK
  have hb1:=hB1 _ _ _ st1 cap1 _ (secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)).property hL1 (positiveTest q) K1 hK1 hqK
  dsimp only
  calc
    _≤ENNReal.ofReal (C0*K0)*ENNReal.ofReal (C1*K1):=
      mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hb0))
        (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hb1))
    _=_:=(ENNReal.ofReal_mul (mul_nonneg hC0 hK0)).symm

include hF in
/-- Actual I_f/V weights, actual whole jointKernel and actual ONE
physical measure: the required upper integral limit at every fixed
ordered inherited root type, with no new statistical input. -/
theorem actual_source_weighted_joint_kernel_integral_upper {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1)→ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (B : ℕ) (cap0 : 2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤B)
    (cap1 : 2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤B)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) (W : ℝ) (hW : 0≤W)
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam)) :
    let wt:=fun x : PositiveLengths (Fintype.card (SlotPattern.Edge p))=>
      let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
      let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
      ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
        L0.val L0.property R hR j hj (positiveTest f)/
          wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
            (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val))*
      ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
        L1.val L1.property S hS k hk (positiveTest q)/
          wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
            (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val))
    ∀eps : ℝ,0<eps→∀ᶠm in atTop,
      (∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),wt x*
        ENNReal.ofReal ((jointKernel P G (twoRootSkeleton p (Equiv.refl _))
          {selectedRoots p 0,selectedRoots p 1} h d (gs m) (ns m) x.val/
          cuspVolume G (gs m) (ns m))/(ns m : ℝ)^2)*∏i,ENNReal.ofReal (x.val i)
          ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W))≤
      (∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),wt x*
        ENNReal.ofReal (fixedModel P G (twoRootSkeleton p (Equiv.refl _))
          {selectedRoots p 0,selectedRoots p 1} h d lam x.val)*∏i,ENNReal.ofReal (x.val i)
          ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W))+
        ENNReal.ofReal eps:=by
  intro wt
  obtain ⟨C,hC,hb⟩:=actual_pair_ratio_product_bounded W0 S0 F hF p h d st0 st1 B cap0 cap1
    R S hR hS j k hj hk f q W hW
  exact actual_two_root_joint_kernel_integral_upper p hConn h d st0 st1 gs ns hg lam hlam hd
    W C hW hC wt hb

end WP.V5.Stage1.PairKernelLimit
