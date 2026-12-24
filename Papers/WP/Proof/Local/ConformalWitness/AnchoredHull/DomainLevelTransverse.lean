import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DomainRegularSlices
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Almost every level of an ambient differentiable scalar is transverse
to the original smooth boundary. The critical-value estimate here is
one-dimensional, applied in actual signed level charts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel

private theorem scalar_critical_values_null_on {g : ℝ → ℝ} (E : Set ℝ)
    (hg : ∀ t ∈ E, DifferentiableAt ℝ g t) :
    volume (g '' {t ∈ E | deriv g t = 0}) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (deriv g t))
  · intro t ht
    exact (hg t ht.1).hasDerivAt.hasFDerivAt.hasFDerivWithinAt
  · intro t ht
    simpa only [ContinuousLinearMap.det_toSpanSingleton] using ht.2

private theorem derivative_pair_injective_of_chart
    (a F : ℂ → ℝ) (b : ℂ →L[ℝ] ℝ)
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (hE : ∀ w, e w = (a w,b w))
    (y : ℂ) (hy : y ∈ e.source) (hyZero : a y = 0)
    (ha : DifferentiableAt ℝ a y) (hF : DifferentiableAt ℝ F y)
    (hi : DifferentiableAt ℝ e.symm (e y))
    (hNotCrit : deriv (fun t : ℝ => F (e.symm (0,t))) (b y) ≠ 0) :
    Function.Injective ((fderiv ℝ a y).prod (fderiv ℝ F y)) := by
  let L := fderiv ℝ a y
  let J := fderiv ℝ e.symm (e y)
  have hY : e y = (0,b y) := by rw [hE,hyZero]
  have hE' : HasFDerivAt e (L.prod b) y := by
    have h := ha.hasFDerivAt.prodMk b.hasFDerivAt
    convert h using 1
    exact funext hE
  have hId : J.comp (L.prod b) = ContinuousLinearMap.id ℝ ℂ := by
    have hEq : e.symm ∘ e =ᶠ[𝓝 y] fun w : ℂ => w := by
      filter_upwards [e.open_source.mem_nhds hy] with w hw
      exact e.left_inv hw
    exact ((hi.hasFDerivAt.comp y hE').congr_of_eventuallyEq hEq.symm).unique
      (hasFDerivAt_id y)
  have hD : deriv (fun t : ℝ => F (e.symm (0,t))) (b y) = fderiv ℝ F y (J (0,1)) := by
    have hInv : HasFDerivAt e.symm J (0,b y) := hY ▸ hi.hasFDerivAt
    have hAt : e.symm (0,b y) = y := hY ▸ e.left_inv hy
    have hLine : HasDerivAt (fun t : ℝ => ((0 : ℝ),t)) (0,1) (b y) :=
      (hasDerivAt_const (b y) (0 : ℝ)).prodMk (hasDerivAt_id (b y))
    have hI := hInv.comp_hasDerivAt (b y) hLine
    have hFinal : HasFDerivAt F (fderiv ℝ F y) (e.symm (0,b y)) := hAt.symm ▸ hF.hasFDerivAt
    exact (hFinal.comp_hasDerivAt (b y) hI).deriv
  have hTan : fderiv ℝ F y (J (0,1)) ≠ 0 := hD ▸ hNotCrit
  intro v w hvw
  let p := v-w
  have hp0 : ((fderiv ℝ a y).prod (fderiv ℝ F y)) p = 0 := by
    rw [show p = v-w from rfl, map_sub,hvw,sub_self]
  have hL0 : L p = 0 := congrArg Prod.fst hp0
  have hF0 : fderiv ℝ F y p = 0 := congrArg Prod.snd hp0
  have hPJ : p = (b p) • J (0,1) := by
    have h := congrFun (congrArg DFunLike.coe hId) p
    change J (L p,b p) = p at h
    rw [hL0] at h
    calc
      p = J (0,b p) := h.symm
      _ = J ((b p) • (0,1)) := by
        congr 1
        apply Prod.ext <;> simp
      _ = _ := by rw [map_smul]
  have hb : b p = 0 := by
    rw [hPJ, map_smul, smul_eq_mul, mul_eq_zero] at hF0
    exact hF0.resolve_right hTan
  have hp : p = 0 := by rw [hPJ,hb,zero_smul]
  exact sub_eq_zero.mp hp

/-- For almost every scalar level, the original smooth frontier has an
actual signed defining chart with differential independent of the
physical scalar differential at every common point in its open domain. -/
theorem actual_smooth_frontier_ae_transverse_to_scalar
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (D : Set (OrbitSurface Γ)) (hSmooth : HasNativeSmoothBoundary Γ D)
    (S : Set ℂ) (hS : IsOpen S) (F : ℂ → ℝ)
    (hF : ∀ z ∈ S, DifferentiableAt ℝ F z) :
    ∀ᵐ t : ℝ ∂volume, ∀ z : ℍ, (z : ℂ) ∈ S →
      OrbitSurface.projection Γ z ∈ frontier D → F (z : ℂ) = t →
      ∃ (W : Set ℂ) (a : ℂ → ℝ), IsOpen W ∧ (z : ℂ) ∈ W ∧
        ContDiffOn ℝ (⊤ : ENat) a W ∧ a (z : ℂ) = 0 ∧
        Function.Injective ((fderiv ℝ a (z : ℂ)).prod (fderiv ℝ F (z : ℂ))) ∧
        ∀ w : ℍ, (w : ℂ) ∈ W → (OrbitSurface.projection Γ w ∈ D ↔ 0 < a (w : ℂ)) := by
  classical
  let X := UpperHalfPlane.coe ⁻¹' S ∩ OrbitSurface.projection Γ ⁻¹' frontier D
  choose W a hW haZ hA ha0 haNZ haDef using
    fun z : X => hSmooth z.val z.property.2
  have hAd (z : X) : ContDiffAt ℝ 1 (a z) (z.val : ℂ) :=
    ((hA z).contDiffAt ((hW z).mem_nhds (haZ z))).of_le (by simp)
  choose b e heZ heEq hInv using fun z : X =>
    exists_real_regular_level_chart_with_coordinates (a z) (z.val : ℂ) (hAd z) (haNZ z)
  have hV (z : X) : ∃ V : Set (ℝ × ℝ), IsOpen V ∧ e z (z.val : ℂ) ∈ V ∧
      ContDiffOn ℝ 1 (e z).symm V := by
    obtain ⟨U,hU,hDU⟩ := (hInv z).contDiffOn le_rfl (by norm_num)
    exact ⟨interior U,isOpen_interior,mem_interior_iff_mem_nhds.mpr hU,hDU.mono interior_subset⟩
  choose V hVo hVz hVdiff using hV
  let O (z : X) : Set ℂ := ((W z ∩ S) ∩ (e z).source) ∩ (e z) ⁻¹' V z
  have hOopen (z : X) : IsOpen (O z) := by
    have hCont : ContinuousOn (e z) ((W z ∩ S) ∩ (e z).source) :=
      (e z).continuousOn.mono inter_subset_right
    exact hCont.isOpen_inter_preimage (((hW z).inter hS).inter (e z).open_source) (hVo z)
  have hOZ (z : X) : (z.val : ℂ) ∈ O z :=
    ⟨⟨⟨haZ z,z.property.1⟩,heZ z⟩,hVz z⟩
  obtain ⟨I,hI,hCover⟩ := (HereditarilyLindelofSpace.isLindelof X).elim_countable_subcover
    (fun z : X => UpperHalfPlane.coe ⁻¹' O z)
    (fun z => (hOopen z).preimage UpperHalfPlane.continuous_coe)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hOZ ⟨x,hx⟩⟩)
  let E (z : X) : Set ℝ := {t | ((0 : ℝ),t) ∈ V z ∧ (e z).symm (0,t) ∈ S}
  let q (z : X) (t : ℝ) : ℝ := F ((e z).symm (0,t))
  have hDiffer (z : X) (t : ℝ) (ht : t ∈ E z) : DifferentiableAt ℝ (q z) t := by
    have hL : DifferentiableAt ℝ (fun r : ℝ => ((0 : ℝ),r)) t :=
      ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)).differentiableAt
    have hInv' := ((hVdiff z).contDiffAt ((hVo z).mem_nhds ht.1)).differentiableAt (by norm_num)
    exact (hF _ ht.2).comp t (hInv'.comp t hL)
  let B := ⋃ z ∈ I, q z '' {t ∈ E z | deriv (q z) t = 0}
  have hB : volume B = 0 := (measure_biUnion_null_iff hI).mpr
    (fun z _ => scalar_critical_values_null_on (E z) (hDiffer z))
  have hGood : ∀ᵐ t : ℝ ∂volume, t ∉ B := by
    rw [ae_iff]
    simpa using hB
  filter_upwards [hGood] with t ht z hzS hzD hFz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover (show z ∈ X from ⟨hzS,hzD⟩))
  obtain ⟨hiI,hzQ⟩ := mem_iUnion.mp hi
  have hzO : (z : ℂ) ∈ O i := hzQ
  have hzW : (z : ℂ) ∈ W i := hzO.1.1.1
  have hzSource : (z : ℂ) ∈ (e i).source := hzO.1.2
  have hMap := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap
  have hFront := hMap.preimage_frontier_eq_frontier_preimage (OrbitSurface.continuous_projection Γ) D
  have haZero := local_signed_frontier_zero Γ D (W i) (hW i) (a i) (hA i).continuousOn
    (haDef i) z hzW (hFront ▸ hzD)
  have heZero : e i (z : ℂ) = (0,b i (z : ℂ)) := by rw [heEq i,haZero]
  have heInv : (e i).symm (0,b i (z : ℂ)) = z := heZero ▸ (e i).left_inv hzSource
  have hEt : b i (z : ℂ) ∈ E i :=
    ⟨heZero ▸ hzO.2,(show (e i).symm (0,b i (z : ℂ)) ∈ S by rwa [heInv])⟩
  have hNot : deriv (q i) (b i (z : ℂ)) ≠ 0 := by
    intro he
    exact ht (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hiI,
      b i (z : ℂ),⟨hEt,he⟩,by dsimp [q]; rw [heInv,hFz]⟩⟩)
  have hAi := ((hA i).contDiffAt ((hW i).mem_nhds hzW)).differentiableAt
    (by simp)
  have hIi := ((hVdiff i).contDiffAt ((hVo i).mem_nhds hzO.2)).differentiableAt
    (by norm_num)
  exact ⟨W i,a i,hW i,hzW,hA i,haZero,
    derivative_pair_injective_of_chart (a i) F (b i) (e i) (heEq i) (z : ℂ)
      hzSource haZero hAi (hF (z : ℂ) hzS) hIi hNot,haDef i⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
