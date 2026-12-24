import Papers.WP.Proof.Local.TwoRootKernelFold.Volumes

/-! The actual independent joint kernel is the product of its two actual
root ratios and the full ORIGINAL cut volume product. This is a finite
identity, not a product-limit or covariance assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairKernelFold
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre WP.V5.Spectral
open WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.GenuineChildCut
open WP.V5.BoundaryRelabelProposal.Actual WP.V5.Stage1.CutBoundary
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PositivePairSource WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PairSigned WP.V5.SignedWP
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)

/-- The actual full component-mass product is the ofReal of the original
cut's real volume product. This is the unnormalized finite WP measure. -/
theorem actual_full_mass_product {n r : ℕ} (D : MulticurveCutData n r)
    (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (x : PositiveLengths r) :
    (∏c : Fin D.components,
      G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c) univ)=
        ENNReal.ofReal (D.volumeProduct G x.val):=by
  have he (c : Fin D.components) :
      G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c) univ=
        ENNReal.ofReal (wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)):=
    (ENNReal.ofReal_toReal (G.finite_volume _ _ _ (st c)
      (D.boundaryLengths_nonneg x.val (fun i=>(x.property i).le) c))).symm
  simp_rw [he]
  unfold MulticurveCutData.volumeProduct
  exact (ENNReal.ofReal_prod_of_nonneg (fun c _=>ENNReal.toReal_nonneg)).symm

/-- Both root I_f/V factors multiply the SAME full cut volume product.
Invalid stable allocations remain zero; no geometric realization, new
normalization field, or independent one-root pattern product is used. -/
theorem independent_kernel_volume_ratios {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (x : PositiveLengths r)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    independentPositiveKernel F p a e x R S hR hS j k hj hk f q=
      let E:=(twoRootSkeleton p e).cutData a.1 a.2
      if st : ∀v,WP.Stable (E.genus v) (E.boundaryCount v) then
        ENNReal.ofReal (sourceWPIntegral F (E.genus (selectedRoots p 0))
          (cuspCount E (selectedRoots p 0)) k1
          (stable_cusp_first E (selectedRoots p 0) (independentFirstLab p e a.1 a.2) (st _))
          (firstSourceLengths p (positiveLengthEquiv e.symm x)).val
          (firstSourceLengths p (positiveLengthEquiv e.symm x)).property R hR j hj (positiveTest f) /
          wpVolume G (E.genus (selectedRoots p 0)) (cuspCount E (selectedRoots p 0)+k1)
            (carrierBoundaryLengths (cuspCount E (selectedRoots p 0))
              (firstSourceLengths p (positiveLengthEquiv e.symm x)).val))*
        ENNReal.ofReal (sourceWPIntegral F (E.genus (selectedRoots p 1))
          (cuspCount E (selectedRoots p 1)) k2
          (stable_cusp_first E (selectedRoots p 1) (independentSecondLab p e a.1 a.2) (st _))
          (secondSourceLengths p (positiveLengthEquiv e.symm x)).val
          (secondSourceLengths p (positiveLengthEquiv e.symm x)).property S hS k hk (positiveTest q) /
          wpVolume G (E.genus (selectedRoots p 1)) (cuspCount E (selectedRoots p 1)+k2)
            (carrierBoundaryLengths (cuspCount E (selectedRoots p 1))
              (secondSourceLengths p (positiveLengthEquiv e.symm x)).val))*
        ENNReal.ofReal (E.volumeProduct G x.val)
      else 0:=by
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  by_cases st : ∀v,WP.Stable (E.genus v) (E.boundaryCount v)
  · let c:=selectedRoots p 0
    let d:=selectedRoots p 1
    let L1:=firstSourceLengths p (positiveLengthEquiv e.symm x)
    let L2:=secondSourceLengths p (positiveLengthEquiv e.symm x)
    let st1:=stable_cusp_first E c (independentFirstLab p e a.1 a.2) (st _)
    let st2:=stable_cusp_first E d (independentSecondLab p e a.1 a.2) (st _)
    let I1:=sourceWPIntegral F (E.genus c) (cuspCount E c) k1 st1 L1.val L1.property R hR j hj (positiveTest f)
    let I2:=sourceWPIntegral F (E.genus d) (cuspCount E d) k2 st2 L2.val L2.property S hS k hk (positiveTest q)
    let V1:=wpVolume G (E.genus c) (cuspCount E c+k1) (carrierBoundaryLengths (cuspCount E c) L1.val)
    let V2:=wpVolume G (E.genus d) (cuspCount E d+k2) (carrierBoundaryLengths (cuspCount E d) L2.val)
    let mass:=fun v : Fin E.components=>G.wpMeasure (E.genus v) (E.boundaryCount v)
      (E.boundaryLengths x.val v) univ
    have hc0 : mass c=ENNReal.ofReal V1:=by
      calc
        _=ENNReal.ofReal (wpVolume G (E.genus c) (E.boundaryCount c) (E.boundaryLengths x.val c)):=
          (ENNReal.ofReal_toReal (G.finite_volume _ _ _ (st c)
            (E.boundaryLengths_nonneg x.val (fun i=>(x.property i).le) c))).symm
        _=_:=congrArg ENNReal.ofReal (independent_root_volumes p e a.1 a.2 st x (G:=G)).1
    have hc1 : mass d=ENNReal.ofReal V2:=by
      calc
        _=ENNReal.ofReal (wpVolume G (E.genus d) (E.boundaryCount d) (E.boundaryLengths x.val d)):=
          (ENNReal.ofReal_toReal (G.finite_volume _ _ _ (st d)
            (E.boundaryLengths_nonneg x.val (fun i=>(x.property i).le) d))).symm
        _=_:=congrArg ENNReal.ofReal (independent_root_volumes p e a.1 a.2 st x (G:=G)).2
    have h1:=actual_root_ofReal_ratio_volume F (E.genus c) (cuspCount E c) k1 st1
      L1.val L1.property R hR j hj (positiveTest f)
    have h2:=actual_root_ofReal_ratio_volume F (E.genus d) (cuspCount E d) k2 st2
      L2.val L2.property S hS k hk (positiveTest q)
    change ENNReal.ofReal (I1/V1)*ENNReal.ofReal V1=ENNReal.ofReal I1 at h1
    change ENNReal.ofReal (I2/V2)*ENNReal.ofReal V2=ENNReal.ofReal I2 at h2
    rw [←hc0] at h1
    rw [←hc1] at h2
    have hcd : c≠d:=fun h=> (by decide : (0 : Fin 2)≠1) ((selectedRoots_injective p) h)
    have hprod : ((∏v∈(Finset.univ.erase c).erase d,mass v)*mass d)*mass c=∏v,mass v:=by
      rw [Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hcd.symm,Finset.mem_univ _⟩),
        Finset.prod_erase_mul _ _ (Finset.mem_univ _)]
      rfl
    have hmass : (∏v,mass v)=ENNReal.ofReal (E.volumeProduct G x.val):=
      actual_full_mass_product E st x
    dsimp only [E] at st
    simp only [independentPositiveKernel,dite_eq_left st]
    change (∏v∈(Finset.univ.erase c).erase d,mass v)*ENNReal.ofReal I1*ENNReal.ofReal I2=
      ENNReal.ofReal (I1/V1)*ENNReal.ofReal (I2/V2)*ENNReal.ofReal (E.volumeProduct G x.val)
    rw [←h1,←h2,←hmass,←hprod]
    ac_rfl
  · dsimp only [E] at st
    simp only [independentPositiveKernel,dite_eq_right st]

end WP.V5.Stage1.PairKernelFold
