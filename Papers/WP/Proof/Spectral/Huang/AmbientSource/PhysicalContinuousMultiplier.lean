import Papers.WP.Proof.Geometry.CoherentSL.Area
import Papers.WP.Proof.Spectral.Huang.AmbientSource.NativeContinuousMultiplier

/-! Transport of the continuous multipliers by the coherent source area isometry. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
set_option autoImplicit false
open Set MeasureTheory
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups CStarAlgebra
namespace WP.V5.Spectral.HuangContinuous

/-- Bidirectional pullback on the physical L² of a measure-preserving
change of quotient representatives. -/
def measuredL2Equiv {E M : Type*} [MeasurableSpace E] [MeasurableSpace M]
    {μ : Measure E} {ν : Measure M} (e : E ≃ᵐ M) (h : MeasurePreserving e μ ν) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν := by
  let T := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ e.symm (h.symm e)
  apply LinearIsometryEquiv.ofSurjective T
  intro f
  let g := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ e h f
  use g
  apply Lp.ext
  have hS := h.symm e
  have hG : (g : E → ℂ) =ᵐ[μ] (f : M → ℂ) ∘ e := Lp.coeFn_compMeasurePreserving f h
  have hF := Lp.coeFn_compMeasurePreserving g hS
  filter_upwards [hF,hS.quasiMeasurePreserving.ae hG] with y hy hg
  exact hy.trans (by simpa only [Function.comp_apply,MeasurableEquiv.apply_symm_apply] using hg)

theorem measuredL2Equiv_const {E M : Type*} [MeasurableSpace E] [MeasurableSpace M]
    {μ : Measure E} {ν : Measure M} (e : E ≃ᵐ M) (h : MeasurePreserving e μ ν) (c : ℂ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    measuredL2Equiv e h ((memLp_const (μ := μ) (p := 2) c).toLp (fun _ => c)) =
      (memLp_const (μ := ν) (p := 2) c).toLp (fun _ => c) := by
  apply Lp.ext
  let f := (memLp_const (μ := μ) (p := 2) c).toLp (fun _ => c)
  have hS := h.symm e
  have hF := Lp.coeFn_compMeasurePreserving f hS
  have hf := (memLp_const (μ := μ) (p := 2) c).coeFn_toLp
  have hC := (memLp_const (μ := ν) (p := 2) c).coeFn_toLp
  filter_upwards [hF,hS.quasiMeasurePreserving.ae hf,hC] with y h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

/-- The native closed operator and the actual trace surface use the same
physical L² through this area-preserving equivalence on their common cover. -/
def sourceNativeL2Equiv (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (l : SL2Lift (sourceDeck S)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    ActualPDE.L2Space l.group ≃ₗᵢ[ℂ] Lp ℂ 2 S.area :=
  let e := (WP.V5.Stage1.CoherentLift.sourceIsometry S hc l).toHomeomorph.toMeasurableEquiv
  measuredL2Equiv e (WP.V5.Stage1.CoherentLift.sourceIsometry_area S hc l)

private def conjugateHilbertMap {E M : Type*} [NormedAddCommGroup E] [NormedAddCommGroup M]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ M]
    (U : E ≃ₗᵢ[ℂ] M) (T : E →L[ℂ] E) : M →L[ℂ] M :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem conjugateHilbertMap_apply {E M : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup M] [InnerProductSpace ℂ E] [InnerProductSpace ℂ M]
    (U : E ≃ₗᵢ[ℂ] M) (T : E →L[ℂ] E) (f : M) :
    conjugateHilbertMap U T f = U (T (U.symm f)) := rfl

private theorem conjugateHilbertMap_selfAdjoint {E M : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup M] [InnerProductSpace ℂ E] [InnerProductSpace ℂ M]
    [CompleteSpace E] [CompleteSpace M]
    (U : E ≃ₗᵢ[ℂ] M) (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (conjugateHilbertMap U T) := by
  have hSymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ (conjugateHilbertMap U T f) g = inner ℂ f (conjugateHilbertMap U T g)
  rw [conjugateHilbertMap_apply,conjugateHilbertMap_apply]
  calc
    _ = inner ℂ (T (U.symm f)) (U.symm g) := by
      simpa only [U.apply_symm_apply] using U.inner_map_map (T (U.symm f)) (U.symm g)
    _ = inner ℂ (U.symm f) (T (U.symm g)) := hSymm _ _
    _ = _ := by
      simpa only [U.apply_symm_apply] using (U.inner_map_map (U.symm f) (T (U.symm g))).symm

private theorem conjugateHilbertMap_nonneg {E M : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup M] [InnerProductSpace ℂ E] [InnerProductSpace ℂ M]
    [CompleteSpace E] [CompleteSpace M]
    (U : E ≃ₗᵢ[ℂ] M) (T : E →L[ℂ] E) (hT : 0 ≤ T) :
    0 ≤ conjugateHilbertMap U T := by
  obtain ⟨hSymm,hForm⟩ := ContinuousLinearMap.isPositive_def.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT)
  have hAdj := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hSymm
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  refine ContinuousLinearMap.isPositive_def.mpr
    ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (conjugateHilbertMap_selfAdjoint U T hAdj),?_⟩
  intro u
  have hx : inner ℂ (conjugateHilbertMap U T u) u =
      inner ℂ (T (U.symm u)) (U.symm u) := by
    rw [conjugateHilbertMap_apply]
    simpa only [U.apply_symm_apply] using U.inner_map_map (T (U.symm u)) (U.symm u)
  change 0 ≤ (inner ℂ (conjugateHilbertMap U T u) u).re
  rw [hx]
  exact hForm _

variable (S : QuotientSurface.{u}) (hc : S.domain = univ) (l : SL2Lift (sourceDeck S))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
  [IsFiniteMeasure (ActualPDE.surfaceArea l.group)]

/-- The original continuous Laplace multiplier on the exact physical
surface used in the source trace. The compatible coherent lift is fixed. -/
def sourceHuangContinuousOperator (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface l.group)))
    (b : HuangMultiplier) : Lp ℂ 2 S.area →L[ℂ] Lp ℂ 2 S.area :=
  conjugateHilbertMap (sourceNativeL2Equiv S hc l) (nativeHuangMultiplier l.group hG hNC b)

def sourceHuangContinuousSqrt (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface l.group)))
    (b : HuangMultiplier) : Lp ℂ 2 S.area →L[ℂ] Lp ℂ 2 S.area :=
  conjugateHilbertMap (sourceNativeL2Equiv S hc l) (nativeHuangSqrt l.group hG hNC b)

theorem sourceHuangContinuousOperator_positive
    (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface l.group))) (b : HuangMultiplier) :
    let M := sourceHuangContinuousOperator S hc l hG hNC b
    IsSelfAdjoint M ∧ 0 ≤ M ∧ M ≤ algebraMap ℝ (Lp ℂ 2 S.area →L[ℂ] Lp ℂ 2 S.area) b.endpoint := by
  dsimp only
  let U := sourceNativeL2Equiv S hc l
  let M := nativeHuangMultiplier l.group hG hNC b
  let a := b.endpoint
  have hBounds := nativeHuangMultiplier_positive l.group hG hNC b
  refine ⟨conjugateHilbertMap_selfAdjoint U M (nativeHuangMultiplier_selfAdjoint l.group hG hNC b),
    conjugateHilbertMap_nonneg U M hBounds.1,?_⟩
  have hUp := conjugateHilbertMap_nonneg U
    (algebraMap ℝ (ActualPDE.L2Space l.group →L[ℂ] ActualPDE.L2Space l.group) a - M)
    (sub_nonneg.mpr hBounds.2)
  apply sub_nonneg.mp
  convert hUp using 1
  apply ContinuousLinearMap.ext
  intro f
  change a • f - conjugateHilbertMap U M f =
    conjugateHilbertMap U (algebraMap ℝ
      (ActualPDE.L2Space l.group →L[ℂ] ActualPDE.L2Space l.group) a - M) f
  rw [conjugateHilbertMap_apply,conjugateHilbertMap_apply,sub_apply,
    ContinuousLinearMap.algebraMap_apply,map_sub]
  change a • f - U (M (U.symm f)) = U ((a:ℂ) • U.symm f) - U (M (U.symm f))
  rw [map_smul,U.apply_symm_apply]
  rfl

theorem sourceHuangContinuousSqrt_square
    (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface l.group))) (b : HuangMultiplier) :
    let R := sourceHuangContinuousSqrt S hc l hG hNC b
    IsSelfAdjoint R ∧ R * R = sourceHuangContinuousOperator S hc l hG hNC b := by
  dsimp only
  let U := sourceNativeL2Equiv S hc l
  let R := nativeHuangSqrt l.group hG hNC b
  let M := nativeHuangMultiplier l.group hG hNC b
  have hR := nativeHuangSqrt_square l.group hG hNC b
  refine ⟨conjugateHilbertMap_selfAdjoint U R hR.1,?_⟩
  apply ContinuousLinearMap.ext
  intro f
  change conjugateHilbertMap U R (conjugateHilbertMap U R f) = conjugateHilbertMap U M f
  simp only [conjugateHilbertMap_apply,U.symm_apply_apply]
  exact congrArg (fun T : ActualPDE.L2Space l.group →L[ℂ] ActualPDE.L2Space l.group =>
    U (T (U.symm f))) hR.2

/-- Pullback to the physical operator retains the exact native spectral
value of every mode below the quarter threshold. -/
theorem sourceHuangContinuousOperator_eigen
    (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface l.group))) (b : HuangMultiplier)
    (ell : ℝ) (hell : 0 ≤ ell) (hq : ell < 1 / 4)
    (v : ActualPDE.L2Space l.group)
    (hv : v ∈ eigenspace (ActualOperator.laplacian l.group hG) ell) :
    let U := sourceNativeL2Equiv S hc l
    sourceHuangContinuousOperator S hc l hG hNC b (U v) =
      (laplaceValue b ell : ℂ) • U v := by
  dsimp only
  unfold sourceHuangContinuousOperator
  rw [conjugateHilbertMap_apply,LinearIsometryEquiv.symm_apply_apply,
    nativeHuangMultiplier_eigen _ _ _ _ ell hell hq v hv,map_smul]

omit [IsFiniteMeasure (ActualPDE.surfaceArea l.group)] in
/-- The area-preserving Hilbert identification sends the physical function
on the coherent cover back to its original L² class. -/
theorem sourceNativeL2Equiv_comp_toLp
    (f : S.Point → ℂ) (hf : MemLp f 2 S.area) :
    let e := (WP.V5.Stage1.CoherentLift.sourceIsometry S hc l).toHomeomorph.toMeasurableEquiv
    let hm := WP.V5.Stage1.CoherentLift.sourceIsometry_area S hc l
    sourceNativeL2Equiv S hc l ((hf.comp_measurePreserving hm).toLp (f ∘ e)) =
      hf.toLp f := by
  dsimp only
  let e := (WP.V5.Stage1.CoherentLift.sourceIsometry S hc l).toHomeomorph.toMeasurableEquiv
  let hm := WP.V5.Stage1.CoherentLift.sourceIsometry_area S hc l
  let u := (hf.comp_measurePreserving hm).toLp (f ∘ e)
  let T := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ e.symm (hm.symm e)
  change T u = hf.toLp f
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u (hm.symm e),
    (hm.symm e).quasiMeasurePreserving.ae (hf.comp_measurePreserving hm).coeFn_toLp,
    hf.coeFn_toLp] with x hx hu hf
  change _ = f (e (e.symm x)) at hu
  rw [e.apply_symm_apply] at hu
  exact hx.trans (hu.trans hf.symm)

/-- The exact original constant eigenvalue holds for every physical
constant, hence for the globally normalized constant removed in J.6. -/
theorem sourceHuangContinuousOperator_constant
    (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface l.group))) (b : HuangMultiplier) (k : ℂ)
    [IsFiniteMeasure S.area] :
    let f := (memLp_const (μ := S.area) (p := 2) k).toLp (fun _ => k)
    sourceHuangContinuousOperator S hc l hG hNC b f = (b.endpoint : ℂ) • f := by
  dsimp only
  let U := sourceNativeL2Equiv S hc l
  let f := (memLp_const (μ := S.area) (p := 2) k).toLp (fun _ => k)
  let u := (memLp_const (μ := ActualPDE.surfaceArea l.group) (p := 2) k).toLp (fun _ => k)
  let M := nativeHuangMultiplier l.group hG hNC b
  have hUF : U u = f := measuredL2Equiv_const _
    (WP.V5.Stage1.CoherentLift.sourceIsometry_area S hc l) k
  have hu : u = k • ActualOperator.oneL2 l.group := by
    unfold u ActualOperator.oneL2
    rw [← MemLp.toLp_const_smul]
    congr
    ext x
    simp
  have hMf : M u = (b.endpoint : ℂ) • u := by
    rw [hu, map_smul, nativeHuangMultiplier_constant, smul_comm k (b.endpoint : ℂ)]
  change conjugateHilbertMap U M f = _
  rw [← hUF,conjugateHilbertMap_apply,U.symm_apply_apply,hMf,map_smul]
  exact congrArg (((b.endpoint : ℂ) • ·)) hUF

end WP.V5.Spectral.HuangContinuous
