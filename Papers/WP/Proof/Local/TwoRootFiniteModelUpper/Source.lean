import Papers.WP.Proof.Local.TwoRootFiniteModelUpper.Limit
import Papers.WP.Proof.Local.TwoRootKernelLimit.Source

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
namespace WP.V5.Stage1.PairModelUpper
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
open WP.Critical
open WP.V5.Stage1.PairKernelLimit WP.V5.Stage1.PairKernelFold
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PositivePairSource WP.V5.Stage1.RootedGenus
open WP.V5.Stage1.LeadingLimit
open WP.V5.Stage1.GlobalPairWP
include hF in
/-- The ORIGINAL actual disjoint-carrier WP integral, normalized by its
actual total source volume and n^2, has the coefficient-one finite model
upper bound. This is a genuine source consumer, not a covariance premise. -/
theorem original_disjoint_source_finite_model_upper (T : MulticurveTopology.{u,v,w,z} G H)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (gs ns : ℕ→ℕ) (hs : ∀m,WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hdens : Tendsto (fun m=>(ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam)) :
    let M:=DisjointSourceWindow.pairRootCap R S j k
    let W:=DisjointSourceWindow.pairCurveWindow R S j k
    ∀eps : ℝ,0<eps→∀ᶠm in atTop,
      ENNReal.ofReal ((cuspVolume G (gs m) (ns m)*(ns m : ℝ)^2)⁻¹)*(∫⁻X,originalDisjointPairSum (SB:=SB) A hcA (hs m) R S j k
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X ∂G.wpMeasure (gs m) (ns m) (fun _=>0))≤
      (∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
        ∑p : SlotPattern (k1+k2),(if (twoRootSkeleton p (Equiv.refl _)).Connected then
        ∑t : (Fin 2→Fin (M+3))×(Fin 2→Fin (M+3)), let h:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.1 0).val else (t.1 1).val
        let d:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.2 0).val else (t.2 1).val
        if hs : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
          WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
          2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2 ∧
          2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2 then
          (∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),(let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 hs.1
            L0.val L0.property R hR j hj (positiveTest f) /
            wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
              (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val))*
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 hs.2.1
            L1.val L1.property S hS k hk (positiveTest q) /
            wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
              (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val))*
          ENNReal.ofReal (fixedModel P G (twoRootSkeleton p (Equiv.refl _))
            ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))) h d lam x.val))*(∏i,ENNReal.ofReal (x.val i)) ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W))
        else 0 else 0))+ENNReal.ofReal eps:=by
  intro M W
  have hW : 0≤W:=by
    change 0 ≤ max (4*R*(2*(j : ℝ)+(2*(j : ℝ))^2)) _
    exact (mul_nonneg (mul_nonneg (by norm_num) hR) (by positivity)).trans (le_max_left _ _)
  let V : ∀k1 k2 : ℕ,SlotPattern (k1+k2)→ℕ→ℝ≥0∞:=fun k1 k2 p m=>
    ENNReal.ofReal ((cuspVolume G (gs m) (ns m)*(ns m : ℝ)^2)⁻¹)*(∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
      (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin (ns m)→Fin (Fintype.card (Vertex p)+1)),admissiblePositiveKernel F (gs m) M p a (Equiv.refl _) x
        R S hR hS j k hj hk f q)*(∏i,ENNReal.ofReal (x.val i)) ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W))
  let Z : ∀k1 k2 : ℕ,SlotPattern (k1+k2)→ℝ≥0∞:=fun k1 k2 p=>
    (if (twoRootSkeleton p (Equiv.refl _)).Connected then
        ∑t : (Fin 2→Fin (M+3))×(Fin 2→Fin (M+3)), let h:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.1 0).val else (t.1 1).val
        let d:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.2 0).val else (t.2 1).val
        if hs : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
          WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
          2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2 ∧
          2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2 then
          (∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),(let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 hs.1
            L0.val L0.property R hR j hj (positiveTest f) /
            wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
              (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val))*
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 hs.2.1
            L1.val L1.property S hS k hk (positiveTest q) /
            wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
              (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val))*
          ENNReal.ofReal (fixedModel P G (twoRootSkeleton p (Equiv.refl _))
            ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))) h d lam x.val))*(∏i,ENNReal.ofReal (x.val i)) ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W))
        else 0 else 0)
  have hp (k1 k2 : ℕ) (p : SlotPattern (k1+k2)) :
      ∀eps : ℝ,0<eps→∀ᶠm in atTop,V k1 k2 p m≤Z k1 k2 p+ENNReal.ofReal eps:=by
    by_cases hConn : (twoRootSkeleton p (Equiv.refl _)).Connected
    · change ∀eps : ℝ,0<eps→∀ᶠm in atTop,V k1 k2 p m≤
        (if (twoRootSkeleton p (Equiv.refl _)).Connected then
          ∑t : (Fin 2→Fin (M+3))×(Fin 2→Fin (M+3)), let h:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.1 0).val else (t.1 1).val
        let d:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.2 0).val else (t.2 1).val
        if hs : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
          WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
          2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2 ∧
          2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2 then
          (∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),(let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 hs.1
            L0.val L0.property R hR j hj (positiveTest f) /
            wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
              (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val))*
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 hs.2.1
            L1.val L1.property S hS k hk (positiveTest q) /
            wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
              (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val))*
          ENNReal.ofReal (fixedModel P G (twoRootSkeleton p (Equiv.refl _))
            ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))) h d lam x.val))*(∏i,ENNReal.ofReal (x.val i)) ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W))
        else 0 else 0)+ENNReal.ofReal eps
      rw [ite_eq_left hConn]
      exact actual_allocation_integral_finite_model_upper W0 S0 F hF M p hConn
        R S hR hS j k hj hk f q W hW gs ns hg lam hlam hdens
    · have hz (m) : V k1 k2 p m=0:=by
        have hk0 (x : PositiveLengths (Fintype.card (SlotPattern.Edge p))) (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin (ns m)→Fin (Fintype.card (Vertex p)+1))) :
            admissiblePositiveKernel F (gs m) M p a (Equiv.refl _) x
              R S hR hS j k hj hk f q=0:=by
          unfold admissiblePositiveKernel
          split_ifs with ha
          · exact (hConn ha.2.2).elim
          · rfl
        simp only [V,hk0,tsum_zero,zero_mul,lintegral_zero,mul_zero]
      have hZ : Z k1 k2 p=0:=by dsimp only [Z];rw [ite_eq_right hConn]
      intro eps _heps
      exact Filter.Eventually.of_forall (fun m=>by rw [hz,hZ];exact zero_le)
  have hslot (k1 k2 : ℕ) : ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹≤1:=by
    apply ENNReal.inv_le_one.mpr
    have h1 : (1 : ℝ≥0∞)≤(k1.factorial : ℝ≥0∞):=by
      exact_mod_cast (show 1≤k1.factorial from Nat.factorial_pos k1)
    have h2 : (1 : ℝ≥0∞)≤(k2.factorial : ℝ≥0∞):=by
      exact_mod_cast (show 1≤k2.factorial from Nat.factorial_pos k2)
    simpa only [one_mul] using mul_le_mul' h1 h2
  have hpair (k1 k2 : ℕ) : ∀eps : ℝ,0<eps→∀ᶠm in atTop,
      ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*(∑p : SlotPattern (k1+k2),V k1 k2 p m)≤
        ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*(∑p : SlotPattern (k1+k2),Z k1 k2 p)+ENNReal.ofReal eps:=by
    apply eventual_unit_weight_upper _ (hslot k1 k2)
    exact eventual_finset_sum_upper Finset.univ (fun p m=>V k1 k2 p m) (fun p=>Z k1 k2 p)
      (fun p _=>hp k1 k2 p)
  have hfirst (k1 : ℕ) : ∀eps : ℝ,0<eps→∀ᶠm in atTop,
      (∑k2∈Finset.range (M+3),((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*(∑p : SlotPattern (k1+k2),V k1 k2 p m))≤
        (∑k2∈Finset.range (M+3),((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*(∑p : SlotPattern (k1+k2),Z k1 k2 p))+ENNReal.ofReal eps:=
    eventual_finset_sum_upper _ _ _ (fun k2 _=>hpair k1 k2)
  have hfull:=eventual_finset_sum_upper (Finset.range (M+3))
    (fun k1 m=>∑k2∈Finset.range (M+3),((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*(∑p : SlotPattern (k1+k2),V k1 k2 p m))
    (fun k1=>∑k2∈Finset.range (M+3),((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*(∑p : SlotPattern (k1+k2),Z k1 k2 p))
    (fun k1 _=>hfirst k1)
  intro eps heps
  filter_upwards [hfull eps heps,hg.eventually_ge_atTop (2*(M+2)+1)] with m hm hgm
  have hLarge : 2*(M+2)<gs m:=by omega
  have hsource:=(original_disjoint_pair_integral_le_canonical_kernels W0 S0 F hF T
    (gs m) (ns m) (hs m) R S hR hS j k hj hk f q hLarge).2
  calc
    _≤ENNReal.ofReal ((cuspVolume G (gs m) (ns m)*(ns m : ℝ)^2)⁻¹)*(∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
        ∑p : SlotPattern (k1+k2),(∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
      (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin (ns m)→Fin (Fintype.card (Vertex p)+1)),admissiblePositiveKernel F (gs m) M p a (Equiv.refl _) x
        R S hR hS j k hj hk f q)*(∏i,ENNReal.ofReal (x.val i)) ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W))):=mul_le_mul' le_rfl hsource
    _=(∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
        ∑p : SlotPattern (k1+k2),V k1 k2 p m):=by
      simp only [V,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k1 _hk1
      apply Finset.sum_congr rfl
      intro k2 _hk2
      apply Finset.sum_congr rfl
      intro p _hp
      ac_rfl
    _≤(∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
        ∑p : SlotPattern (k1+k2),Z k1 k2 p)+ENNReal.ofReal eps:=hm
    _=_:=rfl

end WP.V5.Stage1.PairModelUpper
