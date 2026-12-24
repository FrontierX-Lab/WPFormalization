import Papers.WP.Proof.Local.TwoRootKernelUpper.Observable
import Papers.WP.Proof.Local.TwoRootKernelUpper.Physical
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Joint

/-! Actual original catalogue bound at fixed two root-degrees. It uses
ONE true cut classification/index normalization, not a coarse orbit count. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairKernelUpper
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

open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.PairSigned WP.V5.Stage1.PositivePairSource WP.V5.CutEdgeReindex
/-- The full ORIGINAL actual boundary vector is Borel in positive
physical lengths, retaining every zero cusp and both sides of every edge. -/
theorem measurable_actual_boundary_vector {n r : ℕ} (D : MulticurveCutData n r)
    (c : Fin D.components) : Measurable (fun x : PositiveLengths r=>D.boundaryLengths x.val c):=by
  apply Measurable.of_eval
  intro i
  unfold MulticurveCutData.boundaryLengths
  cases (Fintype.equivFin (D.Boundary c)).symm i with
  | inl b=>exact measurable_const
  | inr b=>exact (measurable_pi_apply b.val.1).comp measurable_subtype_coe

/-- Actual finite WP total masses are Borel by the existing exact volume
polynomial; they are not normalized to probability measures. -/
theorem measurable_actual_component_mass {n r : ℕ} (D : MulticurveCutData n r)
    (c : Fin D.components) (st : WP.Stable (D.genus c) (D.boundaryCount c)) :
    Measurable (fun x : PositiveLengths r=>
      G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c) univ):=by
  have hpoly : Measurable (WP.boundaryVolumeModel P (D.genus c) (D.boundaryCount c)):=by
    unfold WP.boundaryVolumeModel
    fun_prop
  have heq : (fun x : PositiveLengths r=>
      G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c) univ)=
      fun x : PositiveLengths r=>ENNReal.ofReal
        (WP.boundaryVolumeModel P (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)):=by
    funext x
    rw [←WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ st
      (D.boundaryLengths_nonneg x.val (fun i=>(x.property i).le) c)]
    exact (ENNReal.ofReal_toReal (G.finite_volume _ _ _ st
      (D.boundaryLengths_nonneg x.val (fun i=>(x.property i).le) c))).symm
  rw [heq]
  exact (hpoly.comp (measurable_actual_boundary_vector D c)).ennreal_ofReal

/-- Both selected source blocks are Borel functions of ONE physical
vector; repeated loop/seam coordinates are retained literally. -/
theorem measurable_pair_source_vectors {r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) :
    Measurable (fun x : PositiveLengths r=>firstSourceLengths p (positiveLengthEquiv e.symm x)) ∧
      Measurable (fun x : PositiveLengths r=>secondSourceLengths p (positiveLengthEquiv e.symm x)):=by
  constructor
  · apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro i
    change Measurable (fun x : PositiveLengths r=>
      p.slotLengths (fun b=>(positiveLengthEquiv e.symm x).val (edgeLab p b)) (Fin.castAdd k2 i))
    simp_rw [source_slot_length p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i)]
    change Measurable (fun x : PositiveLengths r=>x.val _)
    exact (measurable_pi_apply _).comp measurable_subtype_coe
  · apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro i
    change Measurable (fun x : PositiveLengths r=>
      p.slotLengths (fun b=>(positiveLengthEquiv e.symm x).val (edgeLab p b)) (Fin.natAdd k1 i))
    simp_rw [source_slot_length p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i)]
    change Measurable (fun x : PositiveLengths r=>x.val _)
    exact (measurable_pi_apply _).comp measurable_subtype_coe

include hF in
/-- The independent joint kernel is genuinely Borel: the two ACTUAL
source WP functionals and every outside WP mass use the existing normal
same-source dictionary. No measurability assumption is added to F. -/
theorem measurable_independent_positive_kernel {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    Measurable (fun x : PositiveLengths r=>independentPositiveKernel F p a e x R S hR hS j k hj hk f q):=by
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  by_cases st : ∀v,WP.Stable (E.genus v) (E.boundaryCount v)
  · have hm (v : Fin E.components) := measurable_actual_component_mass E v (st v) (G:=G)
    have hf1:=WP.V5.RootRegularity.measurable_sourceWPIntegral W0 S0 F hF
      (E.genus (selectedRoots p 0)) (cuspCount E (selectedRoots p 0)) k1
      (stable_cusp_first E (selectedRoots p 0) (independentFirstLab p e a.1 a.2) (st _))
      R hR j hj (positiveTest f)
    have hf2:=WP.V5.RootRegularity.measurable_sourceWPIntegral W0 S0 F hF
      (E.genus (selectedRoots p 1)) (cuspCount E (selectedRoots p 1)) k2
      (stable_cusp_first E (selectedRoots p 1) (independentSecondLab p e a.1 a.2) (st _))
      S hS k hk (positiveTest q)
    have hroot:=(measurable_pair_source_vectors p e)
    dsimp only [E] at st
    simp only [independentPositiveKernel,dite_eq_left st]
    exact ((Finset.measurable_prod _ (fun v _=>hm v)).mul
      ((hf1.comp hroot.1).ennreal_ofReal)).mul ((hf2.comp hroot.2).ennreal_ofReal)
  · dsimp only [E] at st
    simp only [independentPositiveKernel,dite_eq_right st]
    exact measurable_const

include hF in
/-- The original normal Euler/cap/connectivity tests are independent of
physical lengths; all admissible and invalid branches are genuinely Borel. -/
theorem measurable_admissible_positive_kernel (g M : ℕ) {n r k1 k2 : ℕ}
    (p : SlotPattern (k1+k2))
    (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    Measurable (fun x : PositiveLengths r=>admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q):=by
  unfold admissiblePositiveKernel
  split_ifs
  · exact measurable_independent_positive_kernel W0 S0 F hF p a e R S hR hS j k hj hk f q
  · exact measurable_const

end WP.V5.Stage1.PairKernelUpper
