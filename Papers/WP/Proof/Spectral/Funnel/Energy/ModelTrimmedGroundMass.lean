import Papers.WP.Proof.Spectral.Funnel.Energy.ModelEndBoundaryMass
import Papers.WP.Proof.Spectral.Funnel.CoreArea.ActualFunnelCoreArea
import Papers.WP.Proof.Spectral.CriticalMatching.CuspObservation.ModelGeometry

/-! The physical mass renormalization in (K.20), on one actual ground
state and its own three end cells. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

universe u v w
namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory Filter
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Spectral.FunnelCoreAreaProof WP.V5.Spectral.NativeActualCoreProof
open WP.V5.Spectral.NativeCorePI1Proof WP.V5.Spectral.MarkedTopologyProof
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates WP.Geometry.HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups ENNReal

private theorem positive_integral_union_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α→ℝ} (hf : Integrable f μ) (hN : ∀ x, 0≤f x) (s t : Set α) :
    (∫ x in s∪t,f x ∂μ)≤(∫ x in s,f x ∂μ)+(∫ x in t,f x ∂μ) := by
  have hN' : ∀ S : Set α, 0≤∫ x in S,f x ∂μ := fun _=>integral_nonneg hN
  have hL (S : Set α) : ENNReal.ofReal (∫ x in S,f x ∂μ)=
      ∫⁻ x in S, ENNReal.ofReal (f x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hf.integrableOn (Eventually.of_forall hN)
  have h := lintegral_union_le (μ:=μ) (fun x=>ENNReal.ofReal (f x)) s t
  rw [←hL,←hL,←hL,←ENNReal.ofReal_add (hN' s) (hN' t)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hN' s) (hN' t))).mp h

private theorem unit_period_sq_norm_le (f : ℝ→ℂ) (hf : Continuous f) (M : ℝ)
    (hM : ∀ t∈Ico (0:ℝ) 1, ‖f t‖≤M) :
    (∫ t in Ico (0:ℝ) 1, ‖f t‖^2)≤M^2 := by
  have hi : IntegrableOn (fun t : ℝ=>‖f t‖^2) (Ico 0 1) :=
    (hf.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  calc
    _ ≤ ∫ _ in Ico (0:ℝ) 1,M^2 :=
      setIntegral_mono_on hi (integrableOn_const (by simp)) measurableSet_Ico
        (fun t ht=>pow_le_pow_left₀ (norm_nonneg _) (hM t ht) 2)
    _ = _ := by simp [MeasureTheory.measureReal_def]

variable {Pψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Pψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}

/-- Normalization of the same actual ground state gives the first
inequality of (K.20)'s mass argument. The upper value bounds are stated
on the literal trimmed core and three literal end traces. -/
theorem actual_model_ground_trimmed_mass_bound_K20_for_frames
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist)
    (g : Fin 2→primitiveParabolics (actualFunnelGroup s)) (P : Fin 2→SL(2,ℝ))
    (hFrame : ∀ i, inFrame (P i) (g i).val=unipotent 1 ∨ inFrame (P i) (g i).val=-unipotent 1) :
    let Γ := actualFunnelGroup s
    let := F.discrete s
    let := F.free s
    let β := actualFunnelEnergy F s
    let k := Real.sqrt (1/4-β)
    ∃ (u : ActualPDE.Surface Γ→ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
      (γ : Γ) (hγ : 2 < |Matrix.trace (γ:SL(2,ℝ)).val|),
      ‖hu.1.2.toLp u‖=1 ∧
      hu.1.2.toLp u∈PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
      (∀ p, (u p).im=0 ∧ 0<(u p).re) ∧
      translationLength (γ:SL(2,ℝ))=s.val ∧
      OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)) =
        frontier (imageDomain Γ (CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group)) ∧
      (let C (i : Fin 2) := OrbitSurface.projection Γ ''
          ((fun z : ℍ=>P i • z) '' horoballStrip 1 4)
       let K := (imageDomain Γ (CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group)) \
          (C 0∪C 1)
       ∀ H : ℝ,
          (∀ p∈K, ‖u p‖≤H) →
          (∀ t∈Ico (0:ℝ) 1, ‖complexConjugatedFermiPullback Γ u (conjugator γ hγ) s.val (0,t)‖≤H) →
          (∀ (i : Fin 2) (t : ℝ), t∈Ico (0:ℝ) 1 → ‖actualLogCuspPullback Γ u (P i) 4 (by norm_num) (0,t)‖≤H) →
          1≤(2*Real.pi+(s.val+1/2)/(2*k))*H^2) := by
  dsimp only
  let Γ := actualFunnelGroup s
  let := F.discrete s
  let := F.free s
  let β := actualFunnelEnergy F s
  let k := Real.sqrt (1/4-β)
  let Λ := sourceParabolicAtWaist s.val s.property
  let C₀ := CoreCover.coreDomain Λ.val.group
  let Core := imageDomain Γ C₀
  let x : Fin 1→ℝ := fun _=>s.val
  have hx : ∀ i,0<x i := fun _=>s.property
  let T := W.typeData 0 3 hs
  let X := PantsDiracProof.pantsPoint (D.typeSource 0 3 hs) (carrierBoundaryLengths 2 x)
    (carrier_lengths_nonnegative 2 x hx)
  obtain ⟨u,hu,_,γ,hγ,hNorm,hEig,hU,hLen,hProj,hTrace,hFi,hCov,_⟩ :=
    actual_model_ground_funnel_geometry D M N F hs s
  refine ⟨u,hu,γ,hγ,hNorm,hEig,hU,hLen,hProj.trans hTrace,?_⟩
  intro R hR hFerm hCusp
  let S (i : Fin 2) := (fun z : ℍ=>P i • z) '' horoballStrip 1 4
  let C (i : Fin 2) := OrbitSurface.projection Γ '' S i
  let U := (axialFermiChart (γ:SL(2,ℝ)) hγ).symm '' (Ioi (0:ℝ) ×ˢ Ico (0:ℝ) 1)
  let E := OrbitSurface.projection Γ '' U
  let K := Core \ (C 0∪C 1)
  let μ := OrbitSurface.area Γ
  let f (p : ActualPDE.Surface Γ) := ‖u p‖^2
  have hPos : 0<1/4-β := sub_pos.mpr (actual_funnel_energy_bounds F s).2
  have hk : 0<k := Real.sqrt_pos.mpr hPos
  have heK : 1/4-k^2=β := by dsimp only [k]; rw [Real.sq_sqrt hPos.le]; ring
  have eig : ActualPDE.IsEigenSection Γ (1/4-k^2) u := heK.symm ▸ hu
  have hInt : Integrable f μ :=
    (memLp_two_iff_integrable_sq_norm hu.1.2.aestronglyMeasurable).mp hu.1.2
  have hOne : (∫ p,f p ∂μ)=1 := by
    have hn : 0≤∫ p,f p ∂μ := integral_nonneg (fun _=>sq_nonneg _)
    rw [Lp.norm_toLp,hu.1.2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at hNorm
    have hNorm' : (ENNReal.ofReal ((∫ p,f p ∂μ)^(2:ℝ)⁻¹)).toReal=1 := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hNorm
    rw [show (2:ℝ)⁻¹=1/2 by norm_num,←Real.sqrt_eq_rpow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hNorm'
    rw [←Real.sq_sqrt hn,hNorm',one_pow]
  have hI (i : Fin 2) : InjOn (OrbitSurface.projection Γ) (S i) := by
    have hS : S i⊆((fun z : ℍ => P i • z) '' horoballStrip 1 1) :=
      image_mono (fun z hz=>⟨hz.1,(by norm_num : (1:ℝ)≤4).trans_lt hz.2⟩)
    exact (actual_unit_cusp_period_injective Γ (P i) (g i).val (g i).property (hFrame i)).mono hS
  have hCMeas (i : Fin 2) : MeasurableSet (C i) :=
    ((Homeomorph.smul (P i) : ℍ≃ₜℍ).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_horoballStrip _ _)).image_of_continuousOn_injOn
        (OrbitSurface.continuous_projection Γ).continuousOn (hI i)
  let l := literalWaistLift s
  have hInv := lift_core_invariant Λ l
  have hCoreM : MeasurableSet Core :=
    (imageDomain_closed Γ C₀ hInv (CoreCover.coreDomain_closed _)).measurableSet
  have hKM : MeasurableSet K := hCoreM.diff ((hCMeas 0).union (hCMeas 1))
  have hArea : μ Core=ENNReal.ofReal (2*Real.pi) := actual_SL_funnel_core_area D M N hs x hx X
  have hKArea : μ K≤ENNReal.ofReal (2*Real.pi) := (measure_mono sdiff_subset).trans_eq hArea
  have hKFin : μ K≠⊤ := ne_of_lt (hKArea.trans_lt ENNReal.ofReal_lt_top)
  have hKNorm : (∫ p in K,f p ∂μ)≤(2*Real.pi)*R^2 := by
    have hh := setIntegral_mono_on hInt.integrableOn
      (integrableOn_const hKFin : IntegrableOn (fun _ : ActualPDE.Surface Γ=>R^2) K μ)
      hKM (fun p hp=>pow_le_pow_left₀ (norm_nonneg _) (hR p hp) 2)
    rw [setIntegral_const,MeasureTheory.measureReal_def,smul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (((ENNReal.toReal_mono ENNReal.ofReal_ne_top hKArea)).trans_eq (ENNReal.toReal_ofReal (by positivity)))
      (sq_nonneg _))
  have hFE : (∫ p in E,f p ∂μ) ≤ s.val*R^2/(2*k) := by
    have h := actual_funnel_end_mass_le_boundary_of_injective_cell Γ u k hk eig γ hγ 0 hFi
    simp only [Real.cosh_zero,mul_one,hLen] at h
    have hf := continuous_complexConjugatedFermiPullback Γ u (hu.1.1.of_le (by simp))
      (conjugator γ hγ) s.val
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (unit_period_sq_norm_le _ (hf.comp (continuous_const.prodMk continuous_id)) R hFerm)
      s.property.le) (by positivity))
  have hCE (i : Fin 2) : (∫ p in C i,f p ∂μ)≤(1/4)*R^2/(2*k) := by
    have h := actual_cusp_end_mass_le_boundary Γ u (P i) 4 (by norm_num) (g i).val
      (hFrame i) k hk eig (hI i)
    have hf := (actual_log_cusp_eigen_equation Γ u (P i) 4 (by norm_num) _ eig).1.continuous
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (unit_period_sq_norm_le _ (hf.comp (continuous_const.prodMk continuous_id)) R (hCusp i))
      (by norm_num)) (by positivity))
  have hAll : (((K∪E)∪C 0)∪C 1)=univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p∈Core
    · by_cases hq : p∈C 0∪C 1
      · rcases hq with hq|hq
        · exact Or.inl (Or.inr hq)
        · exact Or.inr hq
      · exact Or.inl (Or.inl (Or.inl ⟨hp,hq⟩))
    · exact Or.inl (Or.inl (Or.inr (hCov hp)))
  calc
    1 = (∫ p in (((K∪E)∪C 0)∪C 1),f p ∂μ) := by rw [hAll,setIntegral_univ,hOne]
    _ ≤ ((∫ p in K,f p ∂μ)+(∫ p in E,f p ∂μ))+
        (∫ p in C 0,f p ∂μ)+(∫ p in C 1,f p ∂μ) := by
      have h₁ := positive_integral_union_le hInt (fun p=>sq_nonneg ‖u p‖) K E
      have h₂ := positive_integral_union_le hInt (fun p=>sq_nonneg ‖u p‖) (K∪E) (C 0)
      have h₃ := positive_integral_union_le hInt (fun p=>sq_nonneg ‖u p‖) ((K∪E)∪C 0) (C 1)
      linarith
    _ ≤ (2*Real.pi+(s.val+1/2)/(2*k))*R^2 := by
      calc
        _ ≤ 2*Real.pi*R^2+s.val*R^2/(2*k)+(1/4)*R^2/(2*k)+(1/4)*R^2/(2*k) :=
          add_le_add (add_le_add (add_le_add hKNorm hFE) (hCE 0)) (hCE 1)
        _ = _ := by ring

/-- The two genuine cusp classes admit complete normalized cusp data for
the literal K.20 mass inequality. -/
theorem actual_model_ground_trimmed_mass_bound_K20
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let := F.discrete s
    let := F.free s
    let β := actualFunnelEnergy F s
    let k := Real.sqrt (1/4-β)
    ∃ (u : ActualPDE.Surface Γ→ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
      (γ : Γ) (hγ : 2 < |Matrix.trace (γ:SL(2,ℝ)).val|)
      (g : Fin 2→primitiveParabolics Γ) (P : Fin 2→SL(2,ℝ)),
      ‖hu.1.2.toLp u‖=1 ∧
      hu.1.2.toLp u∈PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
      (∀ p, (u p).im=0 ∧ 0<(u p).re) ∧
      (∀ i, inFrame (P i) (g i).val=unipotent 1 ∨ inFrame (P i) (g i).val=-unipotent 1) ∧
      Function.Bijective (fun i=>Quotient.mk (parabolicCuspSetoid Γ) (g i)) ∧
      (let C (i : Fin 2) := OrbitSurface.projection Γ ''
          ((fun z : ℍ=>P i • z) '' horoballStrip 1 4)
       let K := (imageDomain Γ (CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group)) \
          (C 0∪C 1)
       ∀ H : ℝ,
          (∀ p∈K, ‖u p‖≤H) →
          (∀ t∈Ico (0:ℝ) 1, ‖complexConjugatedFermiPullback Γ u (conjugator γ hγ) s.val (0,t)‖≤H) →
          (∀ (i : Fin 2) (t : ℝ), t∈Ico (0:ℝ) 1 → ‖actualLogCuspPullback Γ u (P i) 4 (by norm_num) (0,t)‖≤H) →
          1≤(2*Real.pi+(s.val+1/2)/(2*k))*H^2) := by
  dsimp only
  let Γ := actualFunnelGroup s
  let := F.discrete s
  let := F.free s
  let β := actualFunnelEnergy F s
  let k := Real.sqrt (1/4-β)
  let Λ := sourceParabolicAtWaist s.val s.property
  let C₀ := CoreCover.coreDomain Λ.val.group
  let Core := imageDomain Γ C₀
  let x : Fin 1→ℝ := fun _=>s.val
  have hx : ∀ i,0<x i := fun _=>s.property
  let T := W.typeData 0 3 hs
  let X := PantsDiracProof.pantsPoint (D.typeSource 0 3 hs) (carrierBoundaryLengths 2 x)
    (carrier_lengths_nonnegative 2 x hx)
  obtain ⟨rho,_⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  have hCard : Nat.card (ParabolicCuspClass Γ)=2 :=
    ActualCuspCountProof.actual_funnel_cuspClass_card T.reference T.referencePeripheral T.pants x hx rho
  let : Finite (ParabolicCuspClass Γ) := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype (ParabolicCuspClass Γ) := Fintype.ofFinite _
  have hCard' : Fintype.card (ParabolicCuspClass Γ)=2 := by rwa [←Nat.card_eq_fintype_card]
  let e : Fin 2≃ParabolicCuspClass Γ := (Fintype.equivFinOfCardEq hCard').symm
  choose g P hClass hFrame using
    (fun i : Fin 2=>exists_unit_cusp_class_frame Γ (e i))
  obtain ⟨u,hu,γ,hγ,hNorm,hEig,hU,_,_,hMass⟩ :=
    actual_model_ground_trimmed_mass_bound_K20_for_frames D M N F hs s g P hFrame
  refine ⟨u,hu,γ,hγ,g,P,hNorm,hEig,hU,hFrame,?_,hMass⟩
  have he : (fun i=>Quotient.mk (parabolicCuspSetoid Γ) (g i))=e := funext hClass
  rw [he]
  exact e.bijective

end WP.V5.Spectral.FunnelModes
