import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenEndCutoffLift
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualHyperbolicGreenComplement
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualParabolicCyclicGreenSum
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalCyclicGreenLocalDiagonal
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalSquaredPartitionGreenAnchor

/-! The literal squared geometric partition gives the original complex
initial Green trace, on the same compact core and complete end models. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.ModelZeta
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.SchulzeExact

local instance (a : ℝ≥0) : DiscreteTopology (sourceGroup a) := literalNormalSourceFamily.discrete a
local instance (a : ℝ≥0) : IsCancelSMul (sourceGroup a) ℍ := literalNormalSourceFamily.free a

variable {Γ : Subgroup SL(2, ℝ)}

/-- At an initial pair of real arguments, the kernel profile has the
common continuous value at the coincident lift. -/
def originalInitialGreenDifferenceProfile (r w : ℝ) (c : ℂ) : ℝ → ℂ :=
  Function.update (fun u => freeHyperbolicGreenProfile (r : ℂ) u -
    freeHyperbolicGreenProfile (w : ℂ) u) 0 c

/-- The original nonidentity row on a complete primitive cyclic model. -/
def originalInitialCyclicModelRow (γ : Γ) (r w : ℝ) (z : ℍ) : ℝ :=
  ∑' n : {n : ℤ // n ≠ 0}, ((freeHyperbolicGreenProfile (r : ℂ) (dist z (γ^(n : ℤ) • z))).re -
    (freeHyperbolicGreenProfile (w : ℂ) (dist z (γ^(n : ℤ) • z))).re)

/-- The same nonidentity row as an actual subseries on the original whole surface. -/
def originalInitialCyclicDeckRow (γ : Γ) (r w : ℝ) (z : ℍ) : ℝ :=
  ∑' d : Set.range (originalCyclicDeckConjugate γ),
    ((freeHyperbolicGreenProfile (r : ℂ) (dist z (d.val • z))).re -
      (freeHyperbolicGreenProfile (w : ℂ) (dist z (d.val • z))).re)

/-- The localized true cyclic Green diagonal with the original squared
cutoff, summed over precisely the actual embedded coset lifts. -/
def originalLocalizedCyclicGreenDiagonal (γ : Γ) (P : ℝ → ℂ) (χ : ℍ → ℝ) (z : ℍ) : ℂ :=
  let H := Subgroup.zpowers γ
  let L := Subgroup.zpowers (γ : SL(2, ℝ))
  ∑' q : Γ ⧸ H, let y := q.out⁻¹ • z
    ((χ y)^2 : ℝ) * orbitRegularizedGreenDifferenceKernel L P
      (OrbitSurface.projection L y) (OrbitSurface.projection L y)

private theorem cutoff_sq_bound_of_partition {X ι : Type*} [Fintype ι]
    (θ : X → ℝ) (χ : ι → X → ℝ) (hsq : ∀ q, θ q ^ 2 + ∑ i, χ i q ^ 2 = 1) :
    ∀ i q, ‖χ i q‖ ≤ 1 := by
  classical
  intro i q
  have hi : (χ i q)^2 ≤ ∑ j, (χ j q)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (χ j q)) (Finset.mem_univ i)
  have hB : (χ i q)^2 ≤ 1 := by
    linarith only [hsq q, hi, sq_nonneg (θ q)]
  rw [Real.norm_eq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  simpa only [sq_abs,one_pow] using hB

private theorem cutoff_zero_off_support {X : Type*} [TopologicalSpace X]
    (χ : X → ℝ) (O : Set X) (hSupp : tsupport χ ⊆ O) (q : X) (hq : q ∉ O) : χ q = 0 := by
  by_contra he
  exact hq (hSupp (subset_closure (Function.mem_support.mpr he)))

set_option maxHeartbeats 850000 in
-- The original real trace must be compared with the complex measured end diagonal.
private theorem original_complex_squared_partition_green_anchor
    (F : NormalSourceFamily) (a : ℝ≥0) (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ)
    (hCont : ContinuousOn (originalInitialGreenDifferenceProfile r w c) (Ici 0))
    {ι : Type*} [Fintype ι]
    (core : OrbitSurface (sourceGroup a) → ℝ) (endWt : ι → OrbitSurface (sourceGroup a) → ℝ)
    (hCore : Continuous core) (hCompact : HasCompactSupport core)
    (hSq : ∀ q, core q ^ 2 + ∑ j, endWt j q ^ 2 = 1)
    (model cutout : ι → ℍ → ℝ) (localized : ι → ℍ → ℂ)
    (short : ℍ → ℝ) (complementIntegral : ι → ℝ)
    (hLocal : ∀ j z, localized j z =
      c * ((endWt j (OrbitSurface.projection (sourceGroup a) z)) ^ 2 : ℝ) +
        Complex.ofReal (cutout j z))
    (hModel : ∀ z, (∑ j, model j z) =
      originalParabolicGreenDiagonal (sourceGroup a) r z -
        originalParabolicGreenDiagonal (sourceGroup a) w z + short z)
    (hShort : IntegrableOn short (OrbitSurface.fundamentalDomain (sourceGroup a)))
    (hShortValue : Complex.ofReal (∫ z in OrbitSurface.fundamentalDomain (sourceGroup a), short z) =
      logDeriv (sourceEdgeFactor a) (r : ℂ) / (2 * (r : ℂ) - 1) -
        logDeriv (sourceEdgeFactor a) (w : ℂ) / (2 * (w : ℂ) - 1))
    (hEnd : ∀ j, IntegrableOn (fun z => model j z - cutout j z)
      (OrbitSurface.fundamentalDomain (sourceGroup a)))
    (hEndValue : ∀ j, (∫ z in OrbitSurface.fundamentalDomain (sourceGroup a),
      model j z - cutout j z) = complementIntegral j) :
    let Γ := sourceGroup a
    let D := OrbitSurface.fundamentalDomain Γ
    let P := originalInitialGreenDifferenceProfile r w c
    let T (z : ℍ) := orbitRegularizedGreenDifferenceKernel Γ P
      (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ z) - ∑ j, localized j z
    let d (v : ℝ) : ℂ := 2 * (v : ℂ) - 1
    let S (v : ℝ) := logDeriv (fullSmallSpectralPolynomial F a) (v : ℂ) / d v
    IntegrableOn T D ∧
      (∫ z in D,T z) - Complex.ofReal (∑ j, complementIntegral j) -
        c * Complex.ofReal (∫ z in D, (core (OrbitSurface.projection Γ z))^2) - (S r - S w) =
      actualInitialGreenRegularLogTrace F a r / d r -
        actualInitialGreenRegularLogTrace F a w / d w := by
  intro Γ D P T d S
  let U (z : ℍ) := orbitRegularizedGreenDifferenceKernel Γ P
    (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ z)
  let R (z : ℍ) := (U z).re - c.re * (∑ j, (endWt j (OrbitSurface.projection Γ z))^2) -
    ∑ j, cutout j z
  have hRealC : ((c.re : ℝ) : ℂ) = c :=
    original_free_green_relative_diagonal_ofReal r w hr hw c hCont
  have hEq : T = fun z => Complex.ofReal (R z) := by
    funext z
    have hU : ((U z).re : ℂ) = U z :=
      original_regularized_green_diagonal_ofReal Γ r w hr hw c z hCont
    change U z - ∑ j, localized j z = _
    simp_rw [hLocal]
    unfold R
    simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sum,hU,hRealC,
      Complex.ofReal_pow]
    rw [Finset.sum_add_distrib,Finset.mul_sum,sub_sub]
  obtain ⟨hR,hAnchor⟩ := original_real_squared_partition_green_anchor F a r w hr hw c
    core endWt hCore hCompact hSq model cutout short complementIntegral hModel hShort hShortValue
    hEnd hEndValue
  have hRi : IntegrableOn R D := hR
  rw [hEq]
  refine ⟨hRi.ofReal,?_⟩
  rw [integral_complex_ofReal]
  have hA := hAnchor
  change Complex.ofReal (∫ z in D,R z) - Complex.ofReal (∑ j,complementIntegral j) -
    Complex.ofReal (c.re * (∫ z in D, (core (OrbitSurface.projection Γ z))^2)) -
      (S r - S w) =
    actualInitialGreenRegularLogTrace F a r / d r -
      actualInitialGreenRegularLogTrace F a w / d w at hA
  rwa [Complex.ofReal_mul,hRealC] at hA

/-- The measured whole-surface initial trace with the original
model complements, compact identity coefficient and small polynomial removed. -/
def OriginalPhysicalGreenInitialTraceReadout
    (F : NormalSourceFamily) (a : ℝ≥0) (r w : ℝ) (c : ℂ)
    {ι : Type*} [Fintype ι] (core : OrbitSurface (sourceGroup a) → ℝ)
    (endDiagonal : ι → ℍ → ℂ) (complementIntegral : ι → ℝ) : Prop :=
  let Γ := sourceGroup a
  let D := OrbitSurface.fundamentalDomain Γ
  let P := originalInitialGreenDifferenceProfile r w c
  let T (z : ℍ) := orbitRegularizedGreenDifferenceKernel Γ P
    (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ z) - ∑ j, endDiagonal j z
  let d (v : ℝ) : ℂ := 2 * (v : ℂ) - 1
  let S (v : ℝ) := logDeriv (fullSmallSpectralPolynomial F a) (v : ℂ) / d v
  IntegrableOn T D ∧
    (∫ z in D,T z) - Complex.ofReal (∑ j, complementIntegral j) -
      c * Complex.ofReal (∫ z in D, (core (OrbitSurface.projection Γ z))^2) -
      (S r - S w) =
    actualInitialGreenRegularLogTrace F a r / d r -
      actualInitialGreenRegularLogTrace F a w / d w

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem actual_ordinary_green_cutoff_data
    (j : ParabolicCuspClass Γ) (γ : primitiveParabolics Γ)
    (hForm : inFrame (classUnitFrame Γ j) γ.val = unipotent 1 ∨
      inFrame (classUnitFrame Γ j) γ.val = -unipotent 1)
    (hRegion : ∀ ε, displacementRegion γ.val ε =
      displacementRegion (cuspClassPrimitive Γ j).val ε)
    (e : ℝ) (he : 0 < e) (he' : e ≤ 1 / 4)
    (χQ : OrbitSurface Γ → ℝ) (hχ : Continuous χQ) (hBound : ∀ q, ‖χQ q‖ ≤ 1)
    (hSupport : tsupport χQ ⊆ cuspClassRegionAt Γ (1 / 4) j)
    (hOne : ∀ q ∈ cuspClassRegionAt Γ e j, χQ q = 1)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ)
    (hCont : ContinuousOn (originalInitialGreenDifferenceProfile r w c) (Ici 0)) :
    let V := displacementRegion γ.val (1 / 4)
    let χ := actualGreenEndCutoffLift V χQ
    let D := (fun z : ℍ => classUnitFrame Γ j • z) '' {z : ℍ | z.re ∈ Ico 0 1}
    let Q := originalInitialGreenDifferenceProfile r w c
    let M := originalInitialCyclicModelRow γ.val r w
    let R := actualCyclicScalarPeriodization (Subgroup.zpowers γ.val) (fun y => χ y^2 * M y)
    let J := originalInitialCyclicDeckRow γ.val r w
    (∀ z, originalLocalizedCyclicGreenDiagonal γ.val Q χ z =
      c * ((χQ (OrbitSurface.projection Γ z))^2 : ℝ) + Complex.ofReal (R z)) ∧
    IntegrableOn (fun z => J z - R z) (OrbitSurface.fundamentalDomain Γ) ∧
    (∫ z in OrbitSurface.fundamentalDomain Γ, J z - R z) = ∫ z in D,(1 - χ z^2) * M z := by
  intro V χ D Q M R J
  have hSat (h : Subgroup.zpowers γ.val) (x : ℍ) : h • x ∈ V ↔ x ∈ V := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp h.property
    change ((h : Γ) : SL(2, ℝ)) • x ∈ V ↔ _
    rw [← hn,Subgroup.coe_zpow]
    exact zpow_mem_displacementRegion γ.val (1 / 4) n x
  have hV : IsOpen V := isOpen_displacementRegion _ _
  obtain ⟨_,_,hOff,hInv,hOn⟩ :=
    actual_green_end_cutoff_lift (Subgroup.zpowers γ.val) V hV.measurableSet hSat
      χQ hχ.measurable hBound
  have hVQ : OrbitSurface.projection Γ '' V = cuspClassRegionAt Γ (1 / 4) j := by
    rw [cuspClassRegionAt_representative]
    exact congrArg (fun s => OrbitSurface.projection Γ '' s) (hRegion _)
  have hOffQ q (hq : q ∉ OrbitSurface.projection Γ '' V) : χQ q = 0 :=
    cutoff_zero_off_support χQ _ hSupport q (hVQ ▸ hq)
  have hPow := (original_unit_cusp_cyclic_power_data γ.val γ.property
    (classUnitFrame Γ j) hForm).1
  refine ⟨fun z => ?_,actual_unit_cusp_green_lift_cutout j γ hForm hRegion
    (1 / 4) e he he' le_rfl χQ hχ.measurable hBound hOne r w hr hw⟩
  exact original_embedded_cyclic_green_weighted_diagonal_complex γ.val hPow r w hr hw c hCont
    V (original_parabolic_displacement_cutout_fibres γ.val γ.property (1 / 4) le_rfl)
    χ χQ hOff hInv hOn hOffQ z

set_option maxHeartbeats 900000 in
-- The two choices of finite Option labels carry different true cyclic domains.
/-- The original compact interior, all ordinary cusps and the one marked
positive end give the normalized initial trace on the same physical partition. -/
theorem original_positive_physical_green_initial_trace_fixed_cusps
    (F : NormalSourceFamily) (a : ℝ≥0) (ha : a ≠ 0)
    [Fintype (ParabolicCuspClass (sourceGroup a))]
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ)
    (hCont : ContinuousOn (originalInitialGreenDifferenceProfile r w c) (Ici 0))
    (γ : sourceGroup a) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : sourceGroup a, ∀ k : ℕ, 2 ≤ k → g^k ≠ γ)
    (hLen : translationLength (γ : SL(2, ℝ)) = (a : ℝ))
    (V : Set ℍ) (hV : IsOpen V)
    (hSat : ∀ h : Subgroup.zpowers γ, ∀ x, h • x ∈ V ↔ x ∈ V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection (sourceGroup a) x =
      OrbitSurface.projection (sourceGroup a) y → ∃ h : Subgroup.zpowers γ, h • x = y)
    (e : ℝ) (he : 0 < e) (he' : e ≤ 1 / 4)
    (θ : OrbitSurface (sourceGroup a) → ℝ)
    (χQ : Option (ParabolicCuspClass (sourceGroup a)) → OrbitSurface (sourceGroup a) → ℝ)
    (hθ : Continuous θ) (hθK : HasCompactSupport θ) (hχ : ∀ j, Continuous (χQ j))
    (hSupp : ∀ j, tsupport (χQ j) ⊆ j.elim (OrbitSurface.projection (sourceGroup a) '' V)
      (cuspClassRegionAt (sourceGroup a) (1 / 4)))
    (hOne : ∀ j q, q ∈ cuspClassRegionAt (sourceGroup a) e j → χQ (some j) q = 1)
    (hSq : ∀ q, θ q ^ 2 + ∑ j, χQ j q ^ 2 = 1)
    (g : ParabolicCuspClass (sourceGroup a) → primitiveParabolics (sourceGroup a))
    (hLabel : ∀ j, Quotient.mk (parabolicCuspSetoid (sourceGroup a)) (g j) = j)
    (hForm : ∀ j, inFrame (classUnitFrame (sourceGroup a) j) (g j).val = unipotent 1 ∨
      inFrame (classUnitFrame (sourceGroup a) j) (g j).val = -unipotent 1)
    (hRegion : ∀ j ε,
      displacementRegion (g j).val ε =
        displacementRegion (cuspClassPrimitive (sourceGroup a) j).val ε) :
    let Γ := sourceGroup a
    let gen (j : Option (ParabolicCuspClass Γ)) : Γ := j.elim γ (fun k => (g k).val)
    let W (j : Option (ParabolicCuspClass Γ)) : Set ℍ :=
      j.elim V (fun k => displacementRegion (g k).val (1 / 4))
    let χ (j : Option (ParabolicCuspClass Γ)) := actualGreenEndCutoffLift (W j) (χQ j)
    let L := Subgroup.zpowers (γ : SL(2, ℝ))
    let hL : L ≤ Γ := Subgroup.zpowers_le.mpr γ.property
    let _ : DiscreteTopology L := SubgroupLoops.discrete_of_le L Γ hL
    let _ : IsCancelSMul L ℍ := SubgroupLoops.free_of_le L Γ hL
    let D (j : Option (ParabolicCuspClass Γ)) : Set ℍ :=
      j.elim (OrbitSurface.fundamentalDomain L)
       (fun k => (fun z : ℍ => classUnitFrame Γ k • z) '' {z : ℍ | z.re ∈ Ico 0 1})
    let P := originalInitialGreenDifferenceProfile r w c
    OriginalPhysicalGreenInitialTraceReadout F a r w c θ
      (fun j => originalLocalizedCyclicGreenDiagonal (gen j) P (χ j))
      (fun j => ∫ z in D j,(1 - (χ j z)^2) * originalInitialCyclicModelRow (gen j) r w z) := by
  intro Γ
  classical
  dsimp only
  let gen (j : Option (ParabolicCuspClass Γ)) : Γ := j.elim γ (fun k => (g k).val)
  let W (j : Option (ParabolicCuspClass Γ)) : Set ℍ :=
    j.elim V (fun k => displacementRegion (g k).val (1 / 4))
  let χ (j : Option (ParabolicCuspClass Γ)) := actualGreenEndCutoffLift (W j) (χQ j)
  let L := Subgroup.zpowers (γ : SL(2, ℝ))
  let hL : L ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let : DiscreteTopology L := SubgroupLoops.discrete_of_le L Γ hL
  let : IsCancelSMul L ℍ := SubgroupLoops.free_of_le L Γ hL
  let D (j : Option (ParabolicCuspClass Γ)) : Set ℍ :=
    j.elim (OrbitSurface.fundamentalDomain L)
      (fun k => (fun z : ℍ => classUnitFrame Γ k • z) '' {z : ℍ | z.re ∈ Ico 0 1})
  let P := originalInitialGreenDifferenceProfile r w c
  let M (j : Option (ParabolicCuspClass Γ)) := originalInitialCyclicModelRow (gen j) r w
  let J (j : Option (ParabolicCuspClass Γ)) := originalInitialCyclicDeckRow (gen j) r w
  let R (j : Option (ParabolicCuspClass Γ)) := actualCyclicScalarPeriodization
    (Subgroup.zpowers (gen j)) (fun y => (χ j y)^2 * M j y)
  let E (j : Option (ParabolicCuspClass Γ)) := ∫ z in D j,(1 - (χ j z)^2) * M j z
  let Local (j : Option (ParabolicCuspClass Γ)) :=
    originalLocalizedCyclicGreenDiagonal (gen j) P (χ j)
  have hB := cutoff_sq_bound_of_partition θ χQ hSq
  have hCusp (j : ParabolicCuspClass Γ) := actual_ordinary_green_cutoff_data j
    (g j) (hForm j) (hRegion j) e he he' (χQ (some j)) (hχ _) (hB _) (hSupp _)
    (hOne j) r w hr hw c hCont
  obtain ⟨hMeasW,hBoundW,hOffW,hInvW,hOnW⟩ :=
    actual_green_end_cutoff_lift (Subgroup.zpowers γ) V hV.measurableSet hSat
    (χQ none) (hχ none).measurable (hB none)
  have hOffQ q (hq : q ∉ OrbitSurface.projection Γ '' V) : χQ none q = 0 :=
    cutoff_zero_off_support (χQ none) _ (hSupp none) q hq
  have hPow := (original_hyperbolic_cyclic_power_data γ hγ hPrim).1
  have hWLocal (z : ℍ) : Local none z =
      c * ((χQ none (OrbitSurface.projection Γ z))^2 : ℝ) + Complex.ofReal (R none z) :=
    original_embedded_cyclic_green_weighted_diagonal_complex γ hPow r w hr hw c hCont
      V hFibre (χ none) (χQ none) hOffW hInvW hOnW hOffQ z
  have hWCut := (actual_complete_hyperbolic_green_cutout γ hγ hPrim r w hr hw V hFibre
    (χ none) hMeasW hBoundW hOffW hInvW).2.2
  have hWhole (z : ℍ) : (∑ j, J j z) =
      originalParabolicGreenDiagonal Γ r z - originalParabolicGreenDiagonal Γ w z + J none z := by
    rw [Fintype.sum_option,add_comm (J none z)]
    exact congrArg (fun x => x + J none z)
      ((original_parabolic_green_diagonal_primitive_cusp_sum g
        (classUnitFrame Γ) hLabel hForm r w hr hw z).symm)
  obtain ⟨hIShort,hVShort⟩ :=
    original_hyperbolic_waist_green_difference_integral γ hγ hPrim a ha hLen r w hr hw
  change OriginalPhysicalGreenInitialTraceReadout F a r w c θ Local E
  exact original_complex_squared_partition_green_anchor F a r w hr hw c hCont
    θ χQ hθ hθK hSq J R Local (J none) E
    (fun j => j.casesOn hWLocal (fun k => (hCusp k).1))
    hWhole hIShort hVShort
    (fun j => j.casesOn hWCut.1 (fun k => (hCusp k).2.1))
    (fun j => j.casesOn hWCut.2 (fun k => (hCusp k).2.2))

/-- The original positive physical Green trace with its selected unit cusp frames. -/
theorem original_positive_physical_green_initial_trace
    (F : NormalSourceFamily) (a : ℝ≥0) (ha : a ≠ 0)
    [Fintype (ParabolicCuspClass (sourceGroup a))]
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ)
    (hCont : ContinuousOn (originalInitialGreenDifferenceProfile r w c) (Ici 0))
    (γ : sourceGroup a) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : sourceGroup a, ∀ k : ℕ, 2 ≤ k → g^k ≠ γ)
    (hLen : translationLength (γ : SL(2, ℝ)) = (a : ℝ))
    (V : Set ℍ) (hV : IsOpen V)
    (hSat : ∀ h : Subgroup.zpowers γ, ∀ x, h • x ∈ V ↔ x ∈ V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection (sourceGroup a) x =
      OrbitSurface.projection (sourceGroup a) y → ∃ h : Subgroup.zpowers γ, h • x = y)
    (e : ℝ) (he : 0 < e) (he' : e ≤ 1 / 4)
    (θ : OrbitSurface (sourceGroup a) → ℝ)
    (χQ : Option (ParabolicCuspClass (sourceGroup a)) → OrbitSurface (sourceGroup a) → ℝ)
    (hθ : Continuous θ) (hθK : HasCompactSupport θ) (hχ : ∀ j, Continuous (χQ j))
    (hSupp : ∀ j, tsupport (χQ j) ⊆ j.elim (OrbitSurface.projection (sourceGroup a) '' V)
      (cuspClassRegionAt (sourceGroup a) (1 / 4)))
    (hOne : ∀ j q, q ∈ cuspClassRegionAt (sourceGroup a) e j → χQ (some j) q = 1)
    (hSq : ∀ q, θ q ^ 2 + ∑ j, χQ j q ^ 2 = 1) :
    let Γ := sourceGroup a
    ∃ g : ParabolicCuspClass Γ → primitiveParabolics Γ,
      (∀ j, Quotient.mk (parabolicCuspSetoid Γ) (g j) = j) ∧
      (∀ j, ∀ ε, displacementRegion (g j).val ε =
        displacementRegion (cuspClassPrimitive Γ j).val ε) ∧
      let gen (j : Option (ParabolicCuspClass Γ)) : Γ := j.elim γ (fun k => (g k).val)
      let W (j : Option (ParabolicCuspClass Γ)) : Set ℍ :=
        j.elim V (fun k => displacementRegion (g k).val (1 / 4))
      let χ (j : Option (ParabolicCuspClass Γ)) := actualGreenEndCutoffLift (W j) (χQ j)
      let L := Subgroup.zpowers (γ : SL(2, ℝ))
      let hL : L ≤ Γ := Subgroup.zpowers_le.mpr γ.property
      let _ : DiscreteTopology L := SubgroupLoops.discrete_of_le L Γ hL
      let _ : IsCancelSMul L ℍ := SubgroupLoops.free_of_le L Γ hL
      let D (j : Option (ParabolicCuspClass Γ)) : Set ℍ :=
        j.elim (OrbitSurface.fundamentalDomain L)
         (fun k => (fun z : ℍ => classUnitFrame Γ k • z) '' {z : ℍ | z.re ∈ Ico 0 1})
      let P := originalInitialGreenDifferenceProfile r w c
      OriginalPhysicalGreenInitialTraceReadout F a r w c θ
        (fun j => originalLocalizedCyclicGreenDiagonal (gen j) P (χ j))
        (fun j => ∫ z in D j,(1 - (χ j z)^2) * originalInitialCyclicModelRow (gen j) r w z) := by
  intro Γ
  classical
  choose g hLabel hForm hRegion using (fun j : ParabolicCuspClass Γ =>
    exists_class_green_unit_primitive j)
  exact ⟨g,hLabel,hRegion,original_positive_physical_green_initial_trace_fixed_cusps
    F a ha r w hr hw c hCont γ hγ hPrim hLen V hV hSat hFibre e he he' θ χQ
    hθ hθK hχ hSupp hOne hSq
    g hLabel hForm hRegion⟩

set_option maxHeartbeats 800000 in
-- The cofinite lift still sums every literal primitive signed cusp row.
/-- At zero waist every physical end is an original primitive cusp.
The same original normalized trace uses exactly the cofinite partition. -/
theorem original_zero_physical_green_initial_trace_fixed_cusps
    (F : NormalSourceFamily) [Fintype (ParabolicCuspClass (sourceGroup 0))]
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ)
    (hCont : ContinuousOn (originalInitialGreenDifferenceProfile r w c) (Ici 0))
    (e : ℝ) (he : 0 < e) (he' : e ≤ 1 / 4)
    (θ : OrbitSurface (sourceGroup 0) → ℝ)
    (χQ : ParabolicCuspClass (sourceGroup 0) → OrbitSurface (sourceGroup 0) → ℝ)
    (hθ : Continuous θ) (hθK : HasCompactSupport θ) (hχ : ∀ j, Continuous (χQ j))
    (hSupp : ∀ j, tsupport (χQ j) ⊆ cuspClassRegionAt (sourceGroup 0) (1 / 4) j)
    (hOne : ∀ j q, q ∈ cuspClassRegionAt (sourceGroup 0) e j → χQ j q = 1)
    (hSq : ∀ q, θ q ^ 2 + ∑ j, χQ j q ^ 2 = 1)
    (g : ParabolicCuspClass (sourceGroup 0) → primitiveParabolics (sourceGroup 0))
    (hLabel : ∀ j, Quotient.mk (parabolicCuspSetoid (sourceGroup 0)) (g j) = j)
    (hForm : ∀ j, inFrame (classUnitFrame (sourceGroup 0) j) (g j).val = unipotent 1 ∨
      inFrame (classUnitFrame (sourceGroup 0) j) (g j).val = -unipotent 1)
    (hRegion : ∀ j ε,
      displacementRegion (g j).val ε =
        displacementRegion (cuspClassPrimitive (sourceGroup 0) j).val ε) :
    let Γ := sourceGroup 0
    let V (j : ParabolicCuspClass Γ) := displacementRegion (g j).val (1 / 4)
    let χ (j : ParabolicCuspClass Γ) := actualGreenEndCutoffLift (V j) (χQ j)
    let D (j : ParabolicCuspClass Γ) :=
      (fun z : ℍ => classUnitFrame Γ j • z) '' {z : ℍ | z.re ∈ Ico 0 1}
    let P := originalInitialGreenDifferenceProfile r w c
    OriginalPhysicalGreenInitialTraceReadout F 0 r w c θ
      (fun j => originalLocalizedCyclicGreenDiagonal (g j).val P (χ j))
      (fun j => ∫ z in D j,(1 - (χ j z)^2) * originalInitialCyclicModelRow (g j).val r w z) := by
  intro Γ
  classical
  dsimp only
  let V (j : ParabolicCuspClass Γ) := displacementRegion (g j).val (1 / 4)
  let χ (j : ParabolicCuspClass Γ) := actualGreenEndCutoffLift (V j) (χQ j)
  let D (j : ParabolicCuspClass Γ) :=
    (fun z : ℍ => classUnitFrame Γ j • z) '' {z : ℍ | z.re ∈ Ico 0 1}
  let P := originalInitialGreenDifferenceProfile r w c
  let M (j : ParabolicCuspClass Γ) := originalInitialCyclicModelRow (g j).val r w
  let J (j : ParabolicCuspClass Γ) := originalInitialCyclicDeckRow (g j).val r w
  let R (j : ParabolicCuspClass Γ) := actualCyclicScalarPeriodization
    (Subgroup.zpowers (g j).val) (fun y => (χ j y)^2 * M j y)
  let E (j : ParabolicCuspClass Γ) := ∫ z in D j,(1 - (χ j z)^2) * M j z
  let Local (j : ParabolicCuspClass Γ) := originalLocalizedCyclicGreenDiagonal (g j).val P (χ j)
  have hB := cutoff_sq_bound_of_partition θ χQ hSq
  have hCusp (j : ParabolicCuspClass Γ) := actual_ordinary_green_cutoff_data j
    (g j) (hForm j) (hRegion j) e he he' (χQ j) (hχ _) (hB _) (hSupp _)
    (hOne j) r w hr hw c hCont
  have hWhole (z : ℍ) : (∑ j, J j z) =
      originalParabolicGreenDiagonal Γ r z - originalParabolicGreenDiagonal Γ w z + 0 := by
    rw [add_zero]
    exact (original_parabolic_green_diagonal_primitive_cusp_sum g
        (classUnitFrame Γ) hLabel hForm r w hr hw z).symm
  have hVShort : Complex.ofReal (∫ z in OrbitSurface.fundamentalDomain Γ,(0 : ℝ)) =
      logDeriv (sourceEdgeFactor 0) (r : ℂ) / (2 * (r : ℂ) - 1) -
        logDeriv (sourceEdgeFactor 0) (w : ℂ) / (2 * (w : ℂ) - 1) := by
    have hE : sourceEdgeFactor 0 = fun _ => (1 : ℂ) := funext (fun _ => by simp [sourceEdgeFactor])
    rw [hE]
    simp [logDeriv]
  change OriginalPhysicalGreenInitialTraceReadout F 0 r w c θ Local E
  exact original_complex_squared_partition_green_anchor F 0 r w hr hw c hCont
    θ χQ hθ hθK hSq J R Local (fun _ => 0) E
    (fun j => (hCusp j).1) hWhole integrableOn_zero hVShort
    (fun j => (hCusp j).2.1) (fun j => (hCusp j).2.2)

/-- The original zero physical Green trace with its selected unit cusp frames. -/
theorem original_zero_physical_green_initial_trace
    (F : NormalSourceFamily) [Fintype (ParabolicCuspClass (sourceGroup 0))]
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ)
    (hCont : ContinuousOn (originalInitialGreenDifferenceProfile r w c) (Ici 0))
    (e : ℝ) (he : 0 < e) (he' : e ≤ 1 / 4)
    (θ : OrbitSurface (sourceGroup 0) → ℝ)
    (χQ : ParabolicCuspClass (sourceGroup 0) → OrbitSurface (sourceGroup 0) → ℝ)
    (hθ : Continuous θ) (hθK : HasCompactSupport θ) (hχ : ∀ j, Continuous (χQ j))
    (hSupp : ∀ j, tsupport (χQ j) ⊆ cuspClassRegionAt (sourceGroup 0) (1 / 4) j)
    (hOne : ∀ j q, q ∈ cuspClassRegionAt (sourceGroup 0) e j → χQ j q = 1)
    (hSq : ∀ q, θ q ^ 2 + ∑ j, χQ j q ^ 2 = 1) :
    let Γ := sourceGroup 0
    ∃ g : ParabolicCuspClass Γ → primitiveParabolics Γ,
      (∀ j, Quotient.mk (parabolicCuspSetoid Γ) (g j) = j) ∧
      (∀ j, ∀ ε, displacementRegion (g j).val ε =
        displacementRegion (cuspClassPrimitive Γ j).val ε) ∧
      let V (j : ParabolicCuspClass Γ) := displacementRegion (g j).val (1 / 4)
      let χ (j : ParabolicCuspClass Γ) := actualGreenEndCutoffLift (V j) (χQ j)
      let D (j : ParabolicCuspClass Γ) :=
        (fun z : ℍ => classUnitFrame Γ j • z) '' {z : ℍ | z.re ∈ Ico 0 1}
      let P := originalInitialGreenDifferenceProfile r w c
      OriginalPhysicalGreenInitialTraceReadout F 0 r w c θ
        (fun j => originalLocalizedCyclicGreenDiagonal (g j).val P (χ j))
        (fun j => ∫ z in D j,(1 - (χ j z)^2) * originalInitialCyclicModelRow (g j).val r w z) := by
  intro Γ
  classical
  choose g hLabel hForm hRegion using (fun j : ParabolicCuspClass Γ =>
    exists_class_green_unit_primitive j)
  exact ⟨g,hLabel,hRegion,original_zero_physical_green_initial_trace_fixed_cusps
    F r w hr hw c hCont e he he' θ χQ hθ hθK hχ hSupp hOne hSq
    g hLabel hForm hRegion⟩

end WP.V5.Spectral.SchulzeExact
