import Papers.WP.Proof.Geometry.ActualWeakGradient.FiniteLinearSupport
import Papers.WP.Proof.Geometry.ActualWeakGradient.CompleteWeakEnergy
import Papers.WP.Proof.Geometry.ActualFramedCyclicWeak.ActualCyclicLiftWeakGradient

/-! Subtracting a constant preserves the physical weak energy of a trial.
On pairwise disjoint closed supports the actual quotient energy is diagonal. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory Filter Finset
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2,ℝ))

private theorem upperPlane_open : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd

private def planeProjection (p : Plane) : ActualPDE.Surface Γ :=
  OrbitSurface.projection Γ (UpperHalfPlane.ofComplex ⟨p.1,p.2⟩)

private theorem continuousOn_planeProjection : ContinuousOn (planeProjection Γ) upperPlane := by
  intro p hp
  have hp' : 0 < (⟨p.1,p.2⟩ : ℂ).im := hp
  have hc := (UpperHalfPlane.contMDiffAt_ofComplex (n:=1) hp').continuousAt
  have hmk : (fun q : Plane => (⟨q.1,q.2⟩ : ℂ)) = Complex.equivRealProdCLM.symm := by
    funext q
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  unfold planeProjection
  change ContinuousWithinAt (OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex ∘
    (fun q : Plane => (⟨q.1,q.2⟩ : ℂ))) upperPlane p
  rw [hmk]
  have hc' : ContinuousAt UpperHalfPlane.ofComplex (Complex.equivRealProdCLM.symm p) := by
    rw [←hmk]
    exact hc
  have hm : ContinuousAt (UpperHalfPlane.ofComplex ∘ Complex.equivRealProdCLM.symm) p :=
    hc'.comp Complex.equivRealProdCLM.symm.continuous.continuousAt
  exact ((OrbitSurface.continuous_projection Γ).continuousAt.comp hm).continuousWithinAt

private theorem planeLift_eq_planeProjection (u : ActualPDE.Surface Γ → ℂ)
    {p : Plane} (hp : p ∈ upperPlane) : planeLift Γ u p = u (planeProjection Γ p) := by
  unfold planeLift ActualPDE.zeroExtendedLift planeProjection
  have hp' : 0 < (⟨p.1,p.2⟩ : ℂ).im := hp
  rw [dite_eq_left hp',UpperHalfPlane.ofComplex_apply_of_im_pos hp']

private theorem planeProjection_upstairs (z : ℍ) :
    planeProjection Γ (z.re,z.im) = OrbitSurface.projection Γ z := by
  unfold planeProjection
  congr 1
  exact UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos

/-- Coordinate projection from the upper Euclidean half-plane to the same
actual quotient. -/
def actualPlaneProjection (p : Plane) : ActualPDE.Surface Γ := planeProjection Γ p

theorem continuousOn_actualPlaneProjection : ContinuousOn (actualPlaneProjection Γ) upperPlane :=
  continuousOn_planeProjection Γ

theorem actualPlaneProjection_upstairs (z : ℍ) :
    actualPlaneProjection Γ (z.re,z.im) = OrbitSurface.projection Γ z :=
  planeProjection_upstairs Γ z

/-- Each true weak gradient vanishes almost everywhere over the open
complement of the corresponding physical closed support. -/
theorem actual_weak_gradient_zero_off_support {u : ActualPDE.Surface Γ → ℂ}
    {gx gy : Plane → ℂ} (h : IsWeakGradient Γ u gx gy) :
    ∀ᵐ z : ℍ ∂volume, OrbitSurface.projection Γ z ∉ tsupport u →
      gx (z.re,z.im) = 0 ∧ gy (z.re,z.im) = 0 := by
  let V := upperPlane ∩ (planeProjection Γ) ⁻¹' (tsupport u)ᶜ
  have hV : IsOpen V := (continuousOn_planeProjection Γ).isOpen_inter_preimage
    upperPlane_open (isClosed_tsupport _).isOpen_compl
  have hzero : ∀ p ∈ V, planeLift Γ u p = 0 := fun p hp => by
    rw [planeLift_eq_planeProjection Γ u hp.1]
    exact image_eq_zero_of_notMem_tsupport hp.2
  have hz := weak_gradient_zero_on_open hV inter_subset_left h hzero
  filter_upwards [upperHalfPlane_ae_of_plane_ae ((ae_restrict_iff' hV.measurableSet).mp hz)]
    with z hz hs
  apply hz
  exact ⟨z.im_pos, by simpa only [Set.mem_preimage,mem_compl_iff,planeProjection_upstairs] using hs⟩

private theorem weak_gradient_finset_sum {ι : Type*} (s : Finset ι)
    (f gx gy : ι → Plane → ℂ) (h : ∀ i, WeakGradientOn upperPlane (f i) (gx i) (gy i)) :
    WeakGradientOn upperPlane (∑ i ∈ s, f i) (∑ i ∈ s, gx i) (∑ i ∈ s, gy i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty,sum_empty]
    exact weak_gradient_const upperPlane_open 0
  | insert i s hi hs =>
    simpa only [sum_insert hi] using weak_gradient_add upperPlane_open (h i) hs

/-- The paper's centered sum acts on the same complete actual quotient,
with derivative equal to the finite sum of the supplied true derivatives. -/
theorem actual_weak_gradient_centered_sum {ι : Type*} [Fintype ι]
    (u : ι → ActualPDE.Surface Γ → ℂ) (gx gy : ι → Plane → ℂ)
    (h : ∀ i, IsWeakGradient Γ (u i) (gx i) (gy i)) (a : ι → ℂ) (c : ℂ) :
    IsWeakGradient Γ (fun q => (∑ i, a i * u i q) - c)
      (∑ i, a i • gx i) (∑ i, a i • gy i) := by
  have hs := weak_gradient_finset_sum univ
    (fun i => a i • planeLift Γ (u i)) (fun i => a i • gx i) (fun i => a i • gy i)
    (fun i => weak_gradient_smul (a i) (h i))
  have hs' := weak_gradient_add upperPlane_open hs (weak_gradient_const upperPlane_open (-c))
  apply weakGradientOn_congr_function upperPlane_open.measurableSet ?_ (by simpa only [add_zero] using hs')
  intro p hp
  rw [planeLift_eq_planeProjection Γ _ hp]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul, sub_eq_add_neg]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => congrArg (a i * ·) (planeLift_eq_planeProjection Γ (u i) hp))

private def physicalDensity (gx gy : Plane → ℂ) (z : ℍ) : ℝ≥0∞ :=
  ENNReal.ofReal (z.im^2 * (‖gx (z.re,z.im)‖^2+‖gy (z.re,z.im)‖^2))

private theorem physicalDensity_smul (gx gy : Plane → ℂ) (a : ℂ) (z : ℍ) :
    physicalDensity (a • gx) (a • gy) z = ENNReal.ofReal (‖a‖^2) * physicalDensity gx gy z := by
  unfold physicalDensity
  simp only [Pi.smul_apply,norm_smul,mul_pow]
  rw [← ENNReal.ofReal_mul (sq_nonneg ‖a‖)]
  congr 1
  ring

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A finite centered combination diagonalizes when the component
gradients vanish off pairwise disjoint measurable sets almost everywhere
in the actual fundamental domain. -/
theorem actual_weak_energy_centered_sum_of_disjoint_gradients {ι : Type*} [Fintype ι]
    (u : ι → ActualPDE.Surface Γ → ℂ) (gx gy : ι → Plane → ℂ)
    (h : ∀ i, IsWeakGradient Γ (u i) (gx i) (gy i))
    (S : ι → Set ℍ) (hS : ∀ i, MeasurableSet (S i))
    (hdis : Pairwise (Function.onFun Disjoint S))
    (hloc : ∀ᵐ z ∂(volume : Measure ℍ).restrict (OrbitSurface.fundamentalDomain Γ),
      ∀ i, z ∉ S i → gx i (z.re,z.im) = 0 ∧ gy i (z.re,z.im) = 0)
    (a : ι → ℂ) (c : ℂ) :
    weakEnergy Γ (fun q => (∑ i, a i * u i q) - c) ≤
      ∑ i, ENNReal.ofReal (‖a i‖^2) * gradientEnergy Γ (gx i) (gy i) := by
  classical
  rw [weakEnergy_eq_gradientEnergy Γ (actual_weak_gradient_centered_sum Γ u gx gy h a c)]
  let μ := (volume : Measure ℍ).restrict (OrbitSurface.fundamentalDomain Γ)
  let f := physicalDensity (∑ i, a i • gx i) (∑ i, a i • gy i)
  have hY : MeasurableSet (⋃ i, S i) := MeasurableSet.iUnion hS
  have has (i : ι) (z : ℍ) (hz : z ∈ S i)
      (hzero : ∀ j, z ∉ S j → gx j (z.re,z.im) = 0 ∧ gy j (z.re,z.im) = 0) :
      f z = physicalDensity (a i • gx i) (a i • gy i) z := by
    have hdiff (j : ι) (hij : j ≠ i) : z ∉ S j :=
      fun hj => Set.disjoint_left.mp (hdis hij) hj hz
    have hx : (∑ j, a j • gx j) (z.re,z.im) = (a i • gx i) (z.re,z.im) := by
      simp only [Finset.sum_apply]
      exact Finset.sum_eq_single i (fun j _ hj => by rw [Pi.smul_apply,(hzero j (hdiff j hj)).1,smul_zero]) (by simp)
    have hy : (∑ j, a j • gy j) (z.re,z.im) = (a i • gy i) (z.re,z.im) := by
      simp only [Finset.sum_apply]
      exact Finset.sum_eq_single i (fun j _ hj => by rw [Pi.smul_apply,(hzero j (hdiff j hj)).2,smul_zero]) (by simp)
    simp only [f,physicalDensity,hx,hy]
  have hzero : ∀ᵐ z ∂μ, z ∉ (⋃ i, S i) → f z = 0 := by
    filter_upwards [hloc] with z hz hz0
    have hz' (i : ι) : z ∉ S i := fun hi => hz0 (mem_iUnion.mpr ⟨i,hi⟩)
    simp [f,physicalDensity,Finset.sum_apply,(hz _ (hz' _)).1,(hz _ (hz' _)).2]
  have hslice (i : ι) :
      (∫⁻ z in S i, f z ∂μ) ≤
        ENNReal.ofReal (‖a i‖^2) * gradientEnergy Γ (gx i) (gy i) := by
    calc
      _ = ∫⁻ z in S i, physicalDensity (a i • gx i) (a i • gy i) z ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae hloc,ae_restrict_mem (hS i)] with z hz hi
        exact has i z hi hz
      _ ≤ ∫⁻ z, physicalDensity (a i • gx i) (a i • gy i) z ∂μ :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        have hne : ENNReal.ofReal (‖a i‖^2) ≠ ⊤ := ENNReal.ofReal_ne_top
        simp only [physicalDensity_smul]
        rw [lintegral_const_mul' _ _ hne]
        rfl
  change (∫⁻ z, f z ∂μ) ≤ _
  have hcut : (∫⁻ z, f z ∂μ) = ∫⁻ z in ⋃ i, S i, f z ∂μ := by
    rw [← lintegral_indicator hY]
    apply lintegral_congr_ae
    filter_upwards [hzero] with z hz
    by_cases hm : z ∈ ⋃ i, S i
    · simp only [indicator_of_mem hm]
    · rw [indicator_of_notMem hm, hz hm]
  rw [hcut,lintegral_iUnion hS hdis,tsum_fintype]
  exact Finset.sum_le_sum (fun i _ => hslice i)

/-- Disjoint closed supports imply the almost-everywhere support
condition for the energy of a centered combination. -/
theorem actual_weak_energy_centered_disjoint_sum {ι : Type*} [Fintype ι]
    (u : ι → ActualPDE.Surface Γ → ℂ) (gx gy : ι → Plane → ℂ)
    (h : ∀ i, IsWeakGradient Γ (u i) (gx i) (gy i))
    (hd : Pairwise (fun i j => Disjoint (tsupport (u i)) (tsupport (u j))))
    (a : ι → ℂ) (c : ℂ) :
    weakEnergy Γ (fun q => (∑ i, a i * u i q) - c) ≤
      ∑ i, ENNReal.ofReal (‖a i‖^2) * gradientEnergy Γ (gx i) (gy i) :=
  actual_weak_energy_centered_sum_of_disjoint_gradients Γ u gx gy h
    (fun i => (OrbitSurface.projection Γ) ⁻¹' (tsupport (u i)))
    (fun _i => (OrbitSurface.continuous_projection Γ).measurable
      (isClosed_tsupport _).measurableSet)
    (fun _i _j hij => (hd hij).preimage _)
    (ae_restrict_of_ae (ae_all_iff.mpr (fun i => actual_weak_gradient_zero_off_support Γ (h i))))
    a c

/-- The inverse image of an open physical cap in the original upper
plane. The positivity condition uses the same coordinate chart as
`IsWeakGradient`. -/
def capPlaneDomain (S : Set (ActualPDE.Surface Γ)) : Set Plane :=
  upperPlane ∩ (planeProjection Γ) ⁻¹' S

/-- Local cap energy measured in the actual quotient fundamental domain. -/
def capWeakEnergy (S : Set (ActualPDE.Surface Γ)) (gx gy : Plane → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in (OrbitSurface.projection Γ) ⁻¹' S,
    physicalDensity gx gy z ∂(volume.restrict (OrbitSurface.fundamentalDomain Γ))

/-- A cap trial that vanishes in a neighborhood of its boundary extends
by zero in the actual whole surface form, with exactly its cap energy. -/
theorem actual_cap_weak_gradient_zero_extension
    {S : Set (ActualPDE.Surface Γ)} (hS : IsOpen S)
    {u : ActualPDE.Surface Γ → ℂ} (hSupp : tsupport u ⊆ S)
    {gx gy : Plane → ℂ} (h : WeakGradientOn (capPlaneDomain Γ S) (planeLift Γ u) gx gy) :
    ∃ Gx Gy : Plane → ℂ, IsWeakGradient Γ u Gx Gy ∧
      gradientEnergy Γ Gx Gy = capWeakEnergy Γ S gx gy := by
  let U := capPlaneDomain Γ S
  let V := capPlaneDomain Γ (tsupport u)ᶜ
  let Gx := U.indicator gx
  let Gy := U.indicator gy
  have hU : IsOpen U := (continuousOn_planeProjection Γ).isOpen_inter_preimage upperPlane_open hS
  have hV : IsOpen V := (continuousOn_planeProjection Γ).isOpen_inter_preimage
    upperPlane_open (isClosed_tsupport _).isOpen_compl
  have hcover : U ∪ V = upperPlane := by
    refine le_antisymm (Set.union_subset inter_subset_left inter_subset_left) ?_
    intro p hp
    by_cases hs : planeProjection Γ p ∈ S
    · exact Or.inl ⟨hp,hs⟩
    · exact Or.inr ⟨hp,fun h' => hs (hSupp h')⟩
  have hzero (p : Plane) (hp : p ∈ V) : planeLift Γ u p = 0 := by
    rw [planeLift_eq_planeProjection Γ u hp.1]
    exact image_eq_zero_of_notMem_tsupport hp.2
  have hUL : WeakGradientOn U (planeLift Γ u) Gx Gy :=
    weakGradientOn_congr_gradient_ae h
      (ae_restrict_of_forall_mem hU.measurableSet (fun p hp => (indicator_of_mem hp _).symm))
      (ae_restrict_of_forall_mem hU.measurableSet (fun p hp => (indicator_of_mem hp _).symm))
  have hzeroGrad := weak_gradient_zero_on_open (hU.inter hV) inter_subset_left h
    (fun p hp => hzero p hp.2)
  have hzeroGrad' : ∀ᵐ p ∂volume.restrict V, Gx p = 0 ∧ Gy p = 0 := by
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' (hU.inter hV).measurableSet).mp hzeroGrad),
      ae_restrict_mem hV.measurableSet] with p hpd hpV
    by_cases hpU : p ∈ U
    · simpa only [Gx,Gy,indicator_of_mem hpU] using hpd ⟨hpU,hpV⟩
    · simp only [Gx,Gy,indicator_of_notMem hpU,and_self]
  have hV0 : WeakGradientOn V (planeLift Γ u) 0 0 :=
    weakGradientOn_congr_function hV.measurableSet (fun p hp => (hzero p hp).symm)
      (weak_gradient_const hV 0)
  have hVL : WeakGradientOn V (planeLift Γ u) Gx Gy :=
    weakGradientOn_congr_gradient_ae hV0 (hzeroGrad'.mono (fun p h' => h'.1.symm))
      (hzeroGrad'.mono (fun p h' => h'.2.symm))
  refine ⟨Gx,Gy,?_,?_⟩
  · change WeakGradientOn upperPlane (planeLift Γ u) Gx Gy
    rw [←hcover]
    exact weakGradientOn_union_open hU hV hUL hVL
  · let T := (OrbitSurface.projection Γ) ⁻¹' S
    have hT : MeasurableSet T := (OrbitSurface.continuous_projection Γ).measurable hS.measurableSet
    unfold gradientEnergy capWeakEnergy
    rw [←lintegral_indicator hT]
    apply lintegral_congr
    intro z
    have hE : (z.re,z.im) ∈ U ↔ z ∈ T := by simp [U,T,capPlaneDomain,upperPlane,z.im_pos,planeProjection_upstairs]
    by_cases hz : z ∈ T
    · simp only [indicator_of_mem hz, Gx,Gy,indicator_of_mem (hE.mpr hz), physicalDensity]
    · simp only [indicator_of_notMem hz,Gx,Gy,indicator_of_notMem (hE.not.mpr hz),
        norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,mul_zero,ENNReal.ofReal_zero]

end WP.V5.Stage1.FermiCollar
