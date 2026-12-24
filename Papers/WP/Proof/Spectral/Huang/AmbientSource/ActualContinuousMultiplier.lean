import Papers.WP.Proof.Spectral.Huang.AmbientSource.CutoffOperator
import Papers.WP.Proof.Spectral.Huang.AmbientSource.PhysicalContinuousMultiplier
import Papers.WP.Proof.Spectral.Cusps.ActualCuspAtlasNoncompact

/-! The continuous J.6 functional calculus on the very same surface, area,
and constant vector as the original geometric trace and cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.HuangContinuous WP.V5.Spectral.DetectorProof
open Set MeasureTheory WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped UpperHalfPlane MatrixGroups CStarAlgebra

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) (hn : 1 ≤ n)

local notation "SourceSurface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "SourceArea" => QuotientSurface.area SourceSurface
local notation "CuspsOfSource" => ClassicalWPTypeSource.sourceCusps (ClassicalWPSource.typeData W g n hs) X

include hn in
private theorem actual_cusped_native_noncompact :
    let C := CuspsOfSource
    let _ := C.discrete
    let _ := C.free
    ¬ IsCompact (univ : Set (ActualPDE.Surface C.lift.group)) := by
  dsimp only
  let C := CuspsOfSource
  let := C.discrete
  let := C.free
  have hCount : C.atlas.count = n := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr C.labels).symm
  exact Cusps.actual_noncompact_of_positive_cusp_atlas C.lift.group C.atlas (by omega)

/-- The same actual native resolvent that defines the physical multiplier. -/
def actualHuangNativeShiftedInverse :
    let C := CuspsOfSource
    let _ := C.discrete
    let _ := C.free
    ActualPDE.L2Space C.lift.group →L[ℂ] ActualPDE.L2Space C.lift.group :=
  let C := CuspsOfSource
  let _ := C.discrete
  let _ := C.free
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group) :=
    ⟨lt_top_iff_ne_top.mpr
      (WP.V5.Stage1.CoherentLift.source_lift_finite_area SourceSurface (hc g n X) C.lift)⟩
  nativeShiftedInverse C.lift.group (ActualOperator.closedDifferentialGraph_singleValued C.lift.group)
    (actual_cusped_native_noncompact A B W g n hs X hn)

/-- The spectrum of the same shifted inverse lies in the real unit interval. -/
theorem actualHuangNativeShiftedInverse_data :
    let C := CuspsOfSource
    let _ := C.discrete
    let _ := C.free
    let R := actualHuangNativeShiftedInverse A B W g n hs X hn
    IsSelfAdjoint R ∧ spectrum ℝ R ⊆ Icc 0 1 := by
  dsimp only
  let C := CuspsOfSource
  let _ := C.discrete
  let _ := C.free
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group) :=
    ⟨lt_top_iff_ne_top.mpr
      (WP.V5.Stage1.CoherentLift.source_lift_finite_area SourceSurface (hc g n X) C.lift)⟩
  let hG := ActualOperator.closedDifferentialGraph_singleValued C.lift.group
  let hNC := actual_cusped_native_noncompact A B W g n hs X hn
  exact ⟨nativeShiftedInverse_selfAdjoint _ hG hNC,nativeShiftedInverse_spectrum _ hG hNC⟩

set_option maxHeartbeats 950000 in
/-- The fixed subspace of the original shifted inverse is the zero
eigenspace of the same closed Laplacian. -/
theorem actualHuangNativeShiftedInverse_fixed_iff :
    let C := CuspsOfSource
    let _ := C.discrete
    let _ := C.free
    let hG := ActualOperator.closedDifferentialGraph_singleValued C.lift.group
    ∀ v : ActualPDE.L2Space C.lift.group,
      actualHuangNativeShiftedInverse A B W g n hs X hn v = v ↔
      v ∈ eigenspace (ActualOperator.laplacian C.lift.group hG) 0 := by
  dsimp only
  let C := CuspsOfSource
  let := C.discrete
  let := C.free
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group) :=
    ⟨lt_top_iff_ne_top.mpr
      (WP.V5.Stage1.CoherentLift.source_lift_finite_area SourceSurface (hc g n X) C.lift)⟩
  intro v
  let hG := ActualOperator.closedDifferentialGraph_singleValued C.lift.group
  let hNC := actual_cusped_native_noncompact A B W g n hs X hn
  let R := nativeShiftedInverse C.lift.group hG hNC
  let Δ := ActualOperator.laplacian C.lift.group hG
  have hR : ∀ y, ∃ hD : R y ∈ Δ.domain, Δ ⟨R y,hD⟩ + R y = y :=
    (nativeShiftedInverse_spec C.lift.group hG hNC).1
  have hLeft : ∀ u : Δ.domain, R (Δ u + (u : ActualPDE.L2Space C.lift.group)) = u :=
    (nativeShiftedInverse_spec C.lift.group hG hNC).2.1
  change R v = v ↔ v ∈ eigenspace Δ 0
  constructor
  · intro hv
    have hDom := hR v
    rw [hv] at hDom
    obtain ⟨hD,hA⟩ := hDom
    refine (mem_eigenspace_iff Δ 0 v).mpr ⟨hD,?_⟩
    simp only [Complex.ofReal_zero, zero_smul]
    exact add_right_cancel (hA.trans (zero_add v).symm)
  · intro hv
    obtain ⟨hD,hEig⟩ := (mem_eigenspace_iff Δ 0 v).mp hv
    have h₀ : Δ ⟨v,hD⟩ = 0 := by simpa only [Complex.ofReal_zero, zero_smul] using hEig
    simpa only [h₀,zero_add] using hLeft ⟨v,hD⟩

set_option maxHeartbeats 1200000 in
/-- On each nonnegative energy, the eigenspace of the actual shifted
inverse is the same eigenspace as that of the original closed Laplacian. -/
theorem actualHuangNativeShiftedInverse_eigenspace_iff
    (ell : ℝ) (hell : 0 ≤ ell) :
    let C := CuspsOfSource
    let _ := C.discrete
    let _ := C.free
    let hG := ActualOperator.closedDifferentialGraph_singleValued C.lift.group
    ∀ v : ActualPDE.L2Space C.lift.group,
      actualHuangNativeShiftedInverse A B W g n hs X hn v =
        (((1 + ell)⁻¹ : ℝ) : ℂ) • v ↔
      v ∈ eigenspace (ActualOperator.laplacian C.lift.group hG) ell := by
  dsimp only
  let C := CuspsOfSource
  let := C.discrete
  let := C.free
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group) :=
    ⟨lt_top_iff_ne_top.mpr
      (WP.V5.Stage1.CoherentLift.source_lift_finite_area SourceSurface (hc g n X) C.lift)⟩
  intro v
  let hG := ActualOperator.closedDifferentialGraph_singleValued C.lift.group
  let hNC := actual_cusped_native_noncompact A B W g n hs X hn
  let R := nativeShiftedInverse C.lift.group hG hNC
  let Δ := ActualOperator.laplacian C.lift.group hG
  let r : ℂ := (((1 + ell)⁻¹ : ℝ) : ℂ)
  let d : ℂ := (1 + ell : ℝ)
  have hD₀ : (1 + ell : ℝ) ≠ 0 := by positivity
  have hdr : d * r = 1 := by
    dsimp only [d,r]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hD₀, Complex.ofReal_one]
  have hrd : r * d = 1 := by rw [mul_comm,hdr]
  have hd : d = (ell : ℂ) + 1 := by simp [d, add_comm]
  have hR : ∀ y, ∃ hD : R y ∈ Δ.domain, Δ ⟨R y,hD⟩ + R y = y :=
    (nativeShiftedInverse_spec C.lift.group hG hNC).1
  have hLeft : ∀ u : Δ.domain, R (Δ u + (u : ActualPDE.L2Space C.lift.group)) = u :=
    (nativeShiftedInverse_spec C.lift.group hG hNC).2.1
  change R v = r • v ↔ v ∈ eigenspace Δ ell
  constructor
  · intro hv
    obtain ⟨hDom,hD⟩ := hR v
    let w : Δ.domain := d • ⟨R v,hDom⟩
    have hW : (w : ActualPDE.L2Space C.lift.group) = v := by
      change d • R v = v
      rw [hv,smul_smul,hdr,one_smul]
    have hDm := w.property
    rw [hW] at hDm
    refine (mem_eigenspace_iff Δ ell v).mpr ⟨hDm,?_⟩
    have hSub : (⟨v,hDm⟩ : Δ.domain) = w := Subtype.ext hW.symm
    rw [hSub]
    change Δ (d • ⟨R v,hDom⟩) = (ell : ℂ) • v
    have hRV : d • R v = v := hW
    rw [Δ.map_smul, eq_sub_of_add_eq hD, smul_sub, hRV, hd, add_smul, one_smul, add_sub_cancel_right]
  · intro hv
    obtain ⟨hDom,hEig⟩ := (mem_eigenspace_iff Δ ell v).mp hv
    have h := hLeft ⟨v,hDom⟩
    change R (Δ ⟨v,hDom⟩ + v) = v at h
    have hSum : Δ ⟨v,hDom⟩ + v = d • v := by rw [hEig,hd,add_smul,one_smul]
    rw [hSum, map_smul] at h
    calc
      R v = (r * d) • R v := by rw [hrd,one_smul]
      _ = r • v := by rw [mul_smul,h]

/-- The fixed polynomial and continuous tests of J.6 operate on the actual
common physical Hilbert space of the source trace. -/
def actualHuangContinuousOperator (b : HuangMultiplier) :
    Lp ℂ 2 SourceArea →L[ℂ] Lp ℂ 2 SourceArea :=
  let C := CuspsOfSource
  let _ := C.discrete
  let _ := C.free
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group) :=
    ⟨lt_top_iff_ne_top.mpr
      (WP.V5.Stage1.CoherentLift.source_lift_finite_area SourceSurface (hc g n X) C.lift)⟩
  sourceHuangContinuousOperator SourceSurface (hc g n X) C.lift
    (ActualOperator.closedDifferentialGraph_singleValued C.lift.group)
    (actual_cusped_native_noncompact A B W g n hs X hn) b

/-- The continuous operator is the geometric area isometry applied to the
calculus of the very same closed-Laplace resolvent. -/
theorem actualHuangContinuousOperator_native_cfc (b : HuangMultiplier) :
    let C := CuspsOfSource
    let _ := C.discrete
    let _ := C.free
    let U := sourceNativeL2Equiv SourceSurface (hc g n X) C.lift
    let R := actualHuangNativeShiftedInverse A B W g n hs X hn
    actualHuangContinuousOperator A B W g n hs X hn b =
      U.conjStarAlgEquiv (cfc (p := IsSelfAdjoint) (resolventValue b) R) := rfl

def actualHuangContinuousSqrt (b : HuangMultiplier) :
    Lp ℂ 2 SourceArea →L[ℂ] Lp ℂ 2 SourceArea :=
  let C := CuspsOfSource
  let _ := C.discrete
  let _ := C.free
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group) :=
    ⟨lt_top_iff_ne_top.mpr
      (WP.V5.Stage1.CoherentLift.source_lift_finite_area SourceSurface (hc g n X) C.lift)⟩
  sourceHuangContinuousSqrt SourceSurface (hc g n X) C.lift
    (ActualOperator.closedDifferentialGraph_singleValued C.lift.group)
    (actual_cusped_native_noncompact A B W g n hs X hn) b

/-- The literal square root is the calculus of the same native
shifted inverse transported by the same physical area isometry. -/
theorem actualHuangContinuousSqrt_native_cfc (b : HuangMultiplier) :
    let C := CuspsOfSource
    let _ := C.discrete
    let _ := C.free
    let U := sourceNativeL2Equiv SourceSurface (hc g n X) C.lift
    let R := actualHuangNativeShiftedInverse A B W g n hs X hn
    actualHuangContinuousSqrt A B W g n hs X hn b =
      U.conjStarAlgEquiv (cfc (p := IsSelfAdjoint) (Real.sqrt ∘ resolventValue b) R) := rfl

/-- The printed (0 ≤ A_X ≤ aI) and the square root hold on the actual
source quotient under the same geometry used for `actualTrace`. -/
theorem actualHuangContinuousOperator_positive (b : HuangMultiplier) :
    let M := actualHuangContinuousOperator A B W g n hs X hn b
    let R := actualHuangContinuousSqrt A B W g n hs X hn b
    IsSelfAdjoint M ∧ 0 ≤ M ∧
    M ≤ algebraMap ℝ (Lp ℂ 2 SourceArea →L[ℂ] Lp ℂ 2 SourceArea) b.endpoint ∧
    IsSelfAdjoint R ∧ R * R = M := by
  dsimp only
  let C := CuspsOfSource
  let := C.discrete
  let := C.free
  let : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group) :=
    ⟨lt_top_iff_ne_top.mpr
      (WP.V5.Stage1.CoherentLift.source_lift_finite_area SourceSurface (hc g n X) C.lift)⟩
  let hG := ActualOperator.closedDifferentialGraph_singleValued C.lift.group
  let hNC := actual_cusped_native_noncompact A B W g n hs X hn
  obtain ⟨hSelf,hPos,hLe⟩ := sourceHuangContinuousOperator_positive SourceSurface (hc g n X) C.lift hG hNC b
  exact ⟨hSelf,hPos,hLe,sourceHuangContinuousSqrt_square SourceSurface (hc g n X) C.lift hG hNC b⟩

/-- The true multiplier on the WP source quotient acts on the original
mode of the coherent native Laplacian by the literal spectral coordinate. -/
theorem actualHuangContinuousOperator_eigen (b : HuangMultiplier) (ell : ℝ)
    (hell : 0 ≤ ell) (hq : ell < 1/4) :
    let C := CuspsOfSource
    let _ := C.discrete
    let _ := C.free
    ∀ v : ActualPDE.L2Space C.lift.group,
      v ∈ PartialSpectral.eigenspace
        (ActualOperator.laplacian C.lift.group
          (ActualOperator.closedDifferentialGraph_singleValued C.lift.group)) ell →
      let U := sourceNativeL2Equiv SourceSurface (hc g n X) C.lift
      actualHuangContinuousOperator A B W g n hs X hn b (U v) =
        (laplaceValue b ell : ℂ) • U v := by
  dsimp only
  let C := CuspsOfSource
  let := C.discrete
  let := C.free
  let : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group) :=
    ⟨lt_top_iff_ne_top.mpr
      (WP.V5.Stage1.CoherentLift.source_lift_finite_area SourceSurface (hc g n X) C.lift)⟩
  exact sourceHuangContinuousOperator_eigen SourceSurface (hc g n X) C.lift
    (ActualOperator.closedDifferentialGraph_singleValued C.lift.group)
    (actual_cusped_native_noncompact A B W g n hs X hn) b ell hell hq

/-- The physical normalized constant is a specific multiple of the
native constant on the very same area-preserving quotient. -/
theorem sourceNormalizedConstant_eq_native_constant :
    let C := CuspsOfSource
    let _ := C.discrete
    let _ := C.free
    let _ : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group) :=
      ⟨lt_top_iff_ne_top.mpr
        (WP.V5.Stage1.CoherentLift.source_lift_finite_area SourceSurface (hc g n X) C.lift)⟩
    let k : ℂ := ((Real.sqrt (surfaceArea g n))⁻¹ : ℝ)
    sourceNativeL2Equiv SourceSurface (hc g n X) C.lift (k • ActualOperator.oneL2 C.lift.group) =
      sourceNormalizedConstant A g n X := by
  dsimp only
  let C := CuspsOfSource
  let := C.discrete
  let := C.free
  let : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group) :=
    ⟨lt_top_iff_ne_top.mpr
      (WP.V5.Stage1.CoherentLift.source_lift_finite_area SourceSurface (hc g n X) C.lift)⟩
  let : IsFiniteMeasure SourceArea := ⟨lt_top_iff_ne_top.mpr (QuotientSurface.finite_area SourceSurface)⟩
  let k : ℂ := ((Real.sqrt (surfaceArea g n))⁻¹ : ℝ)
  let U := sourceNativeL2Equiv SourceSurface (hc g n X) C.lift
  let f := (memLp_const (μ := SourceArea) (p := 2) k).toLp (fun _ => k)
  let u := (memLp_const (μ := ActualPDE.surfaceArea C.lift.group) (p := 2) k).toLp (fun _ => k)
  have hu : u = k • ActualOperator.oneL2 C.lift.group := by
    unfold u ActualOperator.oneL2
    rw [← MemLp.toLp_const_smul]
    congr
    ext x
    simp
  have hU : U u = f := measuredL2Equiv_const _
    (WP.V5.Stage1.CoherentLift.sourceIsometry_area SourceSurface (hc g n X) C.lift) k
  change U (k • ActualOperator.oneL2 C.lift.group) = sourceNormalizedConstant A g n X
  rw [← hu,hU]
  apply Lp.ext
  have hi : (sourceNormalizedConstant A g n X : _ → ℂ) =ᵐ[SourceArea] fun _ => k := by
    simpa only [sourceNormalizedConstant,indicator_univ] using
      (indicatorConstLp_coeFn (s := univ) (p := 2) (hμs := (QuotientSurface.finite_area SourceSurface))
        (hs := MeasurableSet.univ) (c := k))
  exact (memLp_const (μ := SourceArea) (p := 2) k).coeFn_toLp.trans hi.symm

set_option maxHeartbeats 950000 in
/-- The resolvent's fixed space transported to the original physical
surface consists of the multiples of its normalized constant. -/
theorem actualHuangNativeShiftedInverse_fixed_constant :
    let C := CuspsOfSource
    let _ := C.discrete
    let _ := C.free
    ∀ v : ActualPDE.L2Space C.lift.group,
      actualHuangNativeShiftedInverse A B W g n hs X hn v = v ↔
      ∃ a : ℂ, sourceNativeL2Equiv SourceSurface (hc g n X) C.lift v =
        a • sourceNormalizedConstant A g n X := by
  dsimp only
  let C := CuspsOfSource
  let := C.discrete
  let := C.free
  let : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group) :=
    ⟨lt_top_iff_ne_top.mpr
      (WP.V5.Stage1.CoherentLift.source_lift_finite_area SourceSurface (hc g n X) C.lift)⟩
  intro v
  let U := sourceNativeL2Equiv SourceSurface (hc g n X) C.lift
  let c := sourceNormalizedConstant A g n X
  let k : ℂ := ((Real.sqrt (surfaceArea g n))⁻¹ : ℝ)
  let hG := ActualOperator.closedDifferentialGraph_singleValued C.lift.group
  have hU : U (k • ActualOperator.oneL2 C.lift.group) = c :=
    sourceNormalizedConstant_eq_native_constant A B W g n hs X
  have hcUnit : ‖c‖ = 1 := sourceNormalizedConstant_norm A B g n X hs
  have hk : k ≠ 0 := by
    intro hk
    rw [hk,zero_smul,map_zero] at hU
    rw [← hU,norm_zero] at hcUnit
    exact zero_ne_one hcUnit
  have hFixed := actualHuangNativeShiftedInverse_fixed_iff A B W g n hs X hn v
  change actualHuangNativeShiftedInverse A B W g n hs X hn v = v ↔ ∃ a : ℂ, U v = a • c
  rw [hFixed, ActualOperator.zero_eigenspace_eq_constants C.lift.group hG, ActualOperator.constants]
  constructor
  · intro hv
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
    refine ⟨a * k⁻¹, ?_⟩
    rw [← hU, ← ha, ← map_smul,smul_smul,inv_mul_cancel_right₀ hk]
  · rintro ⟨a,ha⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨a*k, U.injective ?_⟩
    rw [ha,← hU,← map_smul,smul_smul]

/-- The actual rank-one vector removed in J.6 has the exact printed
endpoint eigenvalue for the constructed continuous operator. -/
theorem actualHuangContinuousOperator_constant (b : HuangMultiplier) :
    actualHuangContinuousOperator A B W g n hs X hn b (sourceNormalizedConstant A g n X) =
      (b.endpoint : ℂ) • sourceNormalizedConstant A g n X := by
  let C := CuspsOfSource
  let := C.discrete
  let := C.free
  let : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group) :=
    ⟨lt_top_iff_ne_top.mpr
      (WP.V5.Stage1.CoherentLift.source_lift_finite_area SourceSurface (hc g n X) C.lift)⟩
  let : IsFiniteMeasure SourceArea := ⟨lt_top_iff_ne_top.mpr (QuotientSurface.finite_area SourceSurface)⟩
  let k : ℂ := ((Real.sqrt (surfaceArea g n))⁻¹ : ℝ)
  have hC : sourceNormalizedConstant A g n X =
      (memLp_const (μ := SourceArea) (p := 2) k).toLp (fun _ => k) := by
    apply Lp.ext
    have hi : (sourceNormalizedConstant A g n X : _ → ℂ) =ᵐ[SourceArea]
        fun _ => k := by
      simpa only [sourceNormalizedConstant,indicator_univ] using
        (indicatorConstLp_coeFn (s := univ) (p := 2) (hμs := (QuotientSurface.finite_area SourceSurface))
          (hs := MeasurableSet.univ) (c := k))
    exact hi.trans (memLp_const (μ := SourceArea) (p := 2) k).coeFn_toLp.symm
  rw [hC]
  exact sourceHuangContinuousOperator_constant SourceSurface (hc g n X) C.lift
    (ActualOperator.closedDifferentialGraph_singleValued C.lift.group)
    (actual_cusped_native_noncompact A B W g n hs X hn) b k

end WP.V5.AmbientSpectral
