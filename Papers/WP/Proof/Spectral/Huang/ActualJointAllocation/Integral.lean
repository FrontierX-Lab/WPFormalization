import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.Rank

/-! Finite actual AH type formula with genuine joint measurability and
Tonelli. Its factors are defined from the same literal actual root WP
averages and the existing complete jointKernel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHJointAllocation
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.CutEdgeReindex
open WP.V5.Stage1.PositivePairSource WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PairKernelFold
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.AHJointKernel

/-- Literal finite inherited-type term. Both root averages are actual
Huang integrals and all outside allocations remain in the jointKernel. -/
def typeKernel {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    (M:HuangBorderedModuliFamily.{u,v,w} G) (g m:ℕ) {n k1 k2:ℕ}
    (p:SlotPattern (k1+k2)) (t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)))
    (x:PositiveLengths (Fintype.card (SlotPattern.Edge p))) (f q:ℝ→ℝ) (R S:ℝ):ℝ≥0∞:=
  let h:=fun v:Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.1 0).val else (t.1 1).val
  let d:=fun v:Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.2 0).val else (t.2 1).val
  if hs:WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
      WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
      2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤ m+2 ∧
      2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤ m+2 then
    ENNReal.ofReal (huangCarrierFibre G M (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 hs.1
      (firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)).val f R)*
    ENNReal.ofReal (huangCarrierFibre G M (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 hs.2.1
      (secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)).val q S)*
    ENNReal.ofReal (jointKernel P G (twoRootSkeleton p (Equiv.refl _))
      ({selectedRoots p 0,selectedRoots p 1}:Finset (Fin (Fintype.card (Vertex p)+1))) h d g n x.val)
  else 0

variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
theorem allocation_sum_eq_type_kernel (g m:ℕ) {n k1 k2:ℕ}
    (p:SlotPattern (k1+k2)) (hConn:(twoRootSkeleton p (Equiv.refl _)).Connected)
    (x:PositiveLengths (Fintype.card (SlotPattern.Edge p))) (f q:ℝ→ℝ) (R S B C:ℝ)
    (hf:HuangTest f R B) (hq:HuangTest q S C) (hfn:∀t,0≤f t) (hqn:∀t,0≤q t):
    (∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
      admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q R S)=
      ∑t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),typeKernel M g m (n:=n) p t x f q R S:=
  all_actual_orbital_allocations_finite_joint_kernels W0 Slices M N g m p hConn x R S B C f q hf hq hfn hqn

include W0 Slices N in
/-- The complete type term is genuinely Borel, proved from its actual
allocation identity. No unproved measurable root selection is required. -/
theorem measurable_type_kernel (g m:ℕ) {n k1 k2:ℕ}
    (p:SlotPattern (k1+k2)) (hConn:(twoRootSkeleton p (Equiv.refl _)).Connected)
    (t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)))
    (f q:ℝ→ℝ) (R S B C:ℝ) (hf:HuangTest f R B) (hq:HuangTest q S C)
    (hfn:∀z,0≤f z) (hqn:∀z,0≤q z):
    Measurable (fun x:PositiveLengths (Fintype.card (SlotPattern.Edge p))=>
      typeKernel M g m (n:=n) p t x f q R S):=by
  let h:=fun v:Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.1 0).val else (t.1 1).val
  let d:=fun v:Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.2 0).val else (t.2 1).val
  let U:Finset (Fin (Fintype.card (Vertex p)+1)):={selectedRoots p 0,selectedRoots p 1}
  by_cases hs:WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
      WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
      2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤ m+2 ∧
      2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤ m+2
  · have heq:(fun x:PositiveLengths (Fintype.card (SlotPattern.Edge p))=>
        typeKernel M g m (n:=n) p t x f q R S)=
        (fun x=>∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          if (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i) then
            admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q R S else 0):=by
      funext x
      unfold typeKernel
      dsimp only
      rw [dite_eq_left hs]
      exact (fixed_types_actual_joint_kernel W0 Slices M N p hConn h d g m hs.1 hs.2.1
        hs.2.2.1 hs.2.2.2 x f q R S B C hf hq hfn hqn).symm
    rw [heq]
    apply Measurable.tsum
    intro a
    split_ifs
    · exact measurable_admissible_orbital_kernel W0 Slices M N g m p a (Equiv.refl _)
        f q R S B C hf hq
    · exact measurable_const
  · have hz:(fun x:PositiveLengths (Fintype.card (SlotPattern.Edge p))=>
        typeKernel M g m (n:=n) p t x f q R S)=fun _=>0:=by
      funext x
      unfold typeKernel
      dsimp only
      exact dite_eq_right hs
    rw [hz]
    exact measurable_const

include W0 Slices N in
/-- Exact integration of ALL labelled allocations into the finite actual
AH type formula, retaining the single independent-edge Jacobian. -/
theorem allocation_integrals_eq_finite_types (g m:ℕ) {n k1 k2:ℕ}
    (p:SlotPattern (k1+k2)) (hConn:(twoRootSkeleton p (Equiv.refl _)).Connected)
    (W:ℝ) (f q:ℝ→ℝ) (R S B C:ℝ) (hf:HuangTest f R B) (hq:HuangTest q S C)
    (hfn:∀z,0≤f z) (hqn:∀z,0≤q z):
    (∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
      ∫⁻x:PositiveLengths (Fintype.card (SlotPattern.Edge p)),
        admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q R S*
          ∏i,ENNReal.ofReal (x.val i)
            ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W))=
      ∑t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),
        ∫⁻x:PositiveLengths (Fintype.card (SlotPattern.Edge p)),typeKernel M g m (n:=n) p t x f q R S*
          ∏i,ENNReal.ofReal (x.val i)
            ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W):=by
  have hJ:Measurable (fun x:PositiveLengths (Fintype.card (SlotPattern.Edge p))=>
      ∏i,ENNReal.ofReal (x.val i)):=
    Finset.measurable_prod _ (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
  have hm(a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1))):
      Measurable (fun x:PositiveLengths (Fintype.card (SlotPattern.Edge p))=>
        admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q R S*
          ∏i,ENNReal.ofReal (x.val i)):=
    (measurable_admissible_orbital_kernel W0 Slices M N g m p a (Equiv.refl _) f q R S B C hf hq).mul hJ
  calc
    _=∫⁻x:PositiveLengths (Fintype.card (SlotPattern.Edge p)),
        (∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q R S)*
          ∏i,ENNReal.ofReal (x.val i)
            ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W):=by
      simp_rw [←ENNReal.tsum_mul_right]
      exact (lintegral_tsum (fun a=>(hm a).aemeasurable)).symm
    _=∫⁻x:PositiveLengths (Fintype.card (SlotPattern.Edge p)),
        ∑t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),typeKernel M g m (n:=n) p t x f q R S*
          ∏i,ENNReal.ofReal (x.val i)
            ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W):=by
      apply lintegral_congr_ae
      filter_upwards [] with x
      rw [allocation_sum_eq_type_kernel W0 Slices M N g m p hConn x f q R S B C hf hq hfn hqn,
        Finset.sum_mul]
    _=_:=lintegral_finsetSum _ (fun t _=>
      (measurable_type_kernel W0 Slices M N g m p hConn t f q R S B C hf hq hfn hqn).mul hJ)

end WP.V5.AHJointAllocation
