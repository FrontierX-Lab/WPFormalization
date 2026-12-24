import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiCylinder
import Papers.WP.Proof.Geometry.ActualSurfaceDirichlet.SimpleCollarEnergy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth loop lifts and compactly supported motions of parallel copies
within their actual Fermi tubes. -/

noncomputable section
set_option autoImplicit false

open Filter Set Metric
open scoped MatrixGroups Manifold Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FreeLoops
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem axial_coordinates_of_equal_points
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    {r₁ r₂ x₁ x₂ : ℝ}
    (hr₁ : |r₁| < Real.arsinh (1 / Real.sinh (translationLength γ / 2)))
    (hr₂ : |r₂| < Real.arsinh (1 / Real.sinh (translationLength γ / 2)))
    (hEqual : OrbitSurface.projection Γ (conjugator γ hγ •
        fermiPoint r₁ (translationLength γ * x₁)) =
      OrbitSurface.projection Γ (conjugator γ hγ •
        fermiPoint r₂ (translationLength γ * x₂))) :
    r₁ = r₂ ∧ ∃ j : ℤ, x₂ = x₁ + j := by
  let ell := translationLength (γ : SL(2, ℝ))
  let width := Real.arsinh (1 / Real.sinh (ell / 2))
  let p₁ : {p : ℝ × AddCircle ell // |p.1| < width} := ⟨(r₁, ((ell * x₁ : ℝ) : AddCircle ell)), hr₁⟩
  let p₂ : {p : ℝ × AddCircle ell // |p.1| < width} := ⟨(r₂, ((ell * x₂ : ℝ) : AddCircle ell)), hr₂⟩
  have hEmbed := actualFermiCylinder_isOpenEmbedding Γ f hf F hF γ hEnd hγ width le_rfl
  have hProj : actualFermiCylinder Γ γ hγ p₁.val = actualFermiCylinder Γ γ hγ p₂.val := by
    change actualFermiCylinder Γ γ hγ (r₁, ((ell * x₁ : ℝ) : AddCircle ell)) =
      actualFermiCylinder Γ γ hγ (r₂, ((ell * x₂ : ℝ) : AddCircle ell))
    rwa [actualFermiCylinder_apply, actualFermiCylinder_apply]
  have hPair := congrArg Subtype.val (hEmbed.injective hProj : p₁ = p₂)
  have hRadius : r₁ = r₂ := congrArg Prod.fst hPair
  have hAngle : ((ell * x₁ : ℝ) : AddCircle ell) = ((ell * x₂ : ℝ) : AddCircle ell) :=
    congrArg Prod.snd hPair
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hAngle.symm)
  simp only [zsmul_eq_mul] at hj
  have hMul : ell * (x₂ - (x₁ + j)) = 0 := by nlinarith only [hj]
  exact ⟨hRadius, j, sub_eq_zero.mp
    ((mul_eq_zero.mp hMul).resolve_left (translationLength_pos γ hγ).ne')⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem axial_shift_periodic
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (r : ℝ) :
    Function.Periodic (fun s : ℝ => OrbitSurface.projection Γ
      (conjugator γ hγ • fermiPoint r (translationLength γ * s))) 1 := by
  intro s
  change OrbitSurface.projection Γ (conjugator γ hγ •
    fermiPoint r (translationLength γ * (s + 1))) = _
  rw [fermiPoint_period_one, ← diagonal_smul, translationLength_eq_traceLength γ hγ]
  rw [← Axial.Deformation.action_via_conjugator γ hγ]
  exact OrbitSurface.projection_smul Γ γ _

private def moebiusComplex (g : SL(2, ℝ)) (u : ℂ) : ℂ :=
  ((algebraMap ℝ ℝ (g 0 0) : ℂ) * u + (algebraMap ℝ ℝ (g 0 1) : ℂ)) /
    ((algebraMap ℝ ℝ (g 1 0) : ℂ) * u + (algebraMap ℝ ℝ (g 1 1) : ℂ))

private theorem moebiusComplex_eq (g : SL(2, ℝ)) (z : ℍ) :
    moebiusComplex g z = ((g • z : ℍ) : ℂ) :=
  (UpperHalfPlane.coe_specialLinearGroup_apply g z).symm

private theorem moebiusComplex_contDiffAt (g : SL(2, ℝ)) (z : ℍ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (moebiusComplex g) (z : ℂ) := by
  let num (u : ℂ) : ℂ := (algebraMap ℝ ℝ (g 0 0) : ℂ) * u +
    (algebraMap ℝ ℝ (g 0 1) : ℂ)
  let den (u : ℂ) : ℂ := (algebraMap ℝ ℝ (g 1 0) : ℂ) * u +
    (algebraMap ℝ ℝ (g 1 1) : ℂ)
  have hNum : ContDiffAt ℂ (⊤ : ℕ∞) num (z : ℂ) := by
    dsimp [num]
    fun_prop
  have hDen : ContDiffAt ℂ (⊤ : ℕ∞) den (z : ℂ) := by
    dsimp [den]
    fun_prop
  have hNonzero : den z ≠ 0 := by
    simpa [den, UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) z
  have hDiv : ContDiffAt ℂ (⊤ : ℕ∞) (fun u => num u / den u) (z : ℂ) :=
    hNum.div hDen hNonzero
  exact hDiv.restrict_scalars ℝ

theorem contDiffAt_moebius_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : SL(2, ℝ)) {q : E → ℍ} {t : E}
    (hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (q s : ℂ)) t) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun s => ((g • q s : ℍ) : ℂ)) t := by
  simpa only [Function.comp_def, moebiusComplex_eq] using
    (moebiusComplex_contDiffAt g (q t)).comp t hq

theorem deriv_ne_zero_moebius_curve (g : SL(2, ℝ)) {q : ℝ → ℍ} {t : ℝ}
    (hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (q s : ℂ)) t)
    (h : deriv (fun s => (q s : ℂ)) t ≠ 0) :
    deriv (fun s => ((g • q s : ℍ) : ℂ)) t ≠ 0 := by
  intro hz
  let c := fun s => ((g • q s : ℍ) : ℂ)
  have hc : DifferentiableAt ℝ c t :=
    (contDiffAt_moebius_curve g hq).differentiableAt (by simp)
  have hinv : DifferentiableAt ℝ (moebiusComplex g⁻¹) (c t) :=
    (moebiusComplex_contDiffAt g⁻¹ (g • q t)).differentiableAt (by simp)
  have hComp := hinv.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt
  change deriv c t = 0 at hz
  rw [hz, map_zero] at hComp
  apply h
  simpa only [Function.comp_def, c, moebiusComplex_eq, inv_smul_smul] using hComp.deriv

private theorem fermi_angular_deriv_ne_zero {ell b d r s : ℝ}
    (hE : 0 < ell) (hD : d ≠ 0)
    (hF : DifferentiableAt ℝ (fun u => ((fermiPoint r (ell * (b + d * u)) : ℍ) : ℂ)) s) :
    deriv (fun u => ((fermiPoint r (ell * (b + d * u)) : ℍ) : ℂ)) s ≠ 0 := by
  intro hz
  have hZero := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hF.hasDerivAt
  rw [hz, map_zero] at hZero
  have hArg : HasDerivAt (fun u => ell * (b + d * u)) (ell * d) s := by
    convert ((hasDerivAt_id s).const_mul d).const_add b |>.const_mul ell using 1
    · ext u
      rfl
    · simp
  have hIm : HasDerivAt (fun u => (fermiPoint r (ell * (b + d * u))).im)
      (Real.exp (ell * (b + d * s)) * (ell * d) / Real.cosh r) s := by
    exact ((Real.hasDerivAt_exp _).comp s hArg).div_const _
  have hEq : Real.exp (ell * (b + d * s)) * (ell * d) / Real.cosh r = 0 := by
    apply hIm.unique
    exact hZero
  exact (div_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero hE.ne' hD))
    (Real.cosh_pos _).ne') hEq

set_option maxHeartbeats 900000 in
-- Elaborate the upstairs smoothness and the quotient period maps together.
/-- Move all parametrized parallels of one actual simple geodesic through
a common positive radial rescaling. Their longitudinal phases and
orientations are fixed, and all lifted relative endpoints are explicit. -/
theorem exists_parallel_family_in_fermi_tube
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (ρ scale : ℝ) (hScale : 0 < scale) (hScaleLe : scale ≤ 1)
    (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength γ / 2)))
    {ι : Type*} (r phase orient : ι → ℝ)
    (hRadii : Function.Injective r) (hInner : ∀ i, |r i| < ρ)
    (hOrient : ∀ i, orient i = 1 ∨ orient i = -1) :
    ∃ L : ι → C(ℝ × ℝ, ℍ),
      (∀ i t s, L i (t, s) = conjugator γ hγ • fermiPoint
        ((1 - (1 - scale) * Real.smoothTransition t) * r i)
        (translationLength γ * (phase i + orient i * s))) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p => ((L i p : ℍ) : ℂ))) ∧
      (∀ i t s, deriv (fun u => (L i (t, u) : ℂ)) s ≠ 0) ∧
      (∀ i t, Function.Periodic (fun s => OrbitSurface.projection Γ (L i (t, s))) 1) ∧
      (∀ i t, InjOn (fun s => OrbitSurface.projection Γ (L i (t, s))) (Ico 0 1)) ∧
      (∀ t, Pairwise (fun i j => Disjoint
        (range (fun s => OrbitSurface.projection Γ (L i (t, s))))
        (range (fun s => OrbitSurface.projection Γ (L j (t, s)))))) ∧
      (∀ i t s, infDist (L i (t, s)) (range (hyperbolicAxis γ hγ)) < ρ) := by
  let a (t : ℝ) := 1 - (1 - scale) * Real.smoothTransition t
  have ha (t : ℝ) : 0 < a t ∧ a t ≤ 1 := by
    have hNonneg : 0 ≤ 1 - scale := sub_nonneg.mpr hScaleLe
    constructor
    · have hmul := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) hNonneg
      dsimp [a]
      linarith
    · exact sub_le_self _ (mul_nonneg hNonneg (Real.smoothTransition.nonneg t))
  let L (i : ι) : C(ℝ × ℝ, ℍ) :=
    ⟨fun p => conjugator γ hγ • fermiPoint (a p.1 * r i)
      (translationLength γ * (phase i + orient i * p.2)),
      (continuous_const_smul (conjugator γ hγ)).comp (fermiChart.symm.continuous.comp
        ((by dsimp [a]; fun_prop :
          Continuous (fun p : ℝ × ℝ => a p.1 * r i)).prodMk (by fun_prop)))⟩
  have hr (i : ι) (t : ℝ) : |a t * r i| < ρ := by
    rw [abs_mul, abs_of_pos (ha t).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha t).2).trans_lt (hInner i)
  have hUp (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (fermiPoint
      (a p.1 * r i) (translationLength γ * (phase i + orient i * p.2)) : ℂ)) := by
    let rad (p : ℝ × ℝ) := a p.1 * r i
    let lon (p : ℝ × ℝ) := translationLength γ * (phase i + orient i * p.2)
    have hRad : ContDiff ℝ (⊤ : ℕ∞) rad := by
      have hTime : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition :=
        Real.smoothTransition.contDiff
      dsimp [rad, a]
      fun_prop
    have hLon : ContDiff ℝ (⊤ : ℕ∞) lon := by dsimp [lon]; fun_prop
    have hExp : ContDiff ℝ (⊤ : ℕ∞) (fun p => Real.exp (lon p)) :=
      Real.contDiff_exp.comp hLon
    have hSin : ContDiff ℝ (⊤ : ℕ∞) (fun p => Real.sinh (rad p)) :=
      Real.contDiff_sinh.comp hRad
    have hCos : ContDiff ℝ (⊤ : ℕ∞) (fun p => Real.cosh (rad p)) :=
      Real.contDiff_cosh.comp hRad
    have hRe := (hExp.mul hSin).div hCos (fun p => (Real.cosh_pos (rad p)).ne')
    have hIm := hExp.div hCos (fun p => (Real.cosh_pos (rad p)).ne')
    change ContDiff ℝ (⊤ : ℕ∞) (fun p => (fermiPoint (rad p) (lon p) : ℂ))
    convert (Complex.ofRealCLM.contDiff.comp hRe).add
      ((Complex.ofRealCLM.contDiff.comp hIm).mul
        (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ => Complex.I))) using 1
    ext p : 1
    apply Complex.ext <;> simp [fermiPoint, -Complex.ofReal_exp,
      -Complex.ofReal_sinh, -Complex.ofReal_cosh]
  refine ⟨L, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact contDiff_iff_contDiffAt.mpr fun p => contDiffAt_moebius_curve
      (conjugator γ hγ) ((hUp i).contDiffAt (x := p))
  · intro i t s
    have hQ : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ =>
        (fermiPoint (a t * r i) (translationLength γ * (phase i + orient i * u)) : ℂ)) s := by
      have hMap : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (t, u)) := by fun_prop
      exact ((hUp i).comp hMap).contDiffAt
    have hNZ : orient i ≠ 0 := (hOrient i).elim (fun h => by rw [h]; norm_num)
      (fun h => by rw [h]; norm_num)
    let ell := translationLength (γ : SL(2, ℝ))
    let rr := a t * r i
    let b := phase i
    let d := orient i
    let q : ℝ → ℍ := fun u => fermiPoint rr (ell * (b + d * u))
    have hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => (q u : ℂ)) s := hQ
    have hqDiff : DifferentiableAt ℝ (fun u => (q u : ℂ)) s := hq.differentiableAt (by simp)
    have hqNZ : deriv (fun u => (q u : ℂ)) s ≠ 0 :=
      fermi_angular_deriv_ne_zero (ell := ell) (r := rr) (b := b) (d := d) (s := s)
        (translationLength_pos γ hγ) hNZ hqDiff
    change deriv (fun u => ((conjugator γ hγ • q u : ℍ) : ℂ)) s ≠ 0
    exact deriv_ne_zero_moebius_curve (conjugator γ hγ) hq hqNZ
  · intro i t s
    have hp := axial_shift_periodic Γ γ hγ (a t * r i)
    change OrbitSurface.projection Γ (conjugator γ hγ •
      fermiPoint (a t * r i) (translationLength γ * (phase i + orient i * (s + 1)))) =
      OrbitSurface.projection Γ (conjugator γ hγ •
      fermiPoint (a t * r i) (translationLength γ * (phase i + orient i * s)))
    rcases hOrient i with h | h
    · rw [h, one_mul, one_mul, ← add_assoc]
      exact hp _
    · rw [h]
      have hArg : phase i + -1 * (s + 1) = (phase i + -1 * s) - 1 := by ring
      rw [hArg]
      exact hp.sub_eq _
  · intro i t p hp q hq hEqual
    obtain ⟨_, j, hj⟩ := axial_coordinates_of_equal_points Γ f hf F hF γ hEnd hγ
      ((hr i t).trans_le hρ) ((hr i t).trans_le hρ) hEqual
    have hInteger : (-1 : ℝ) < (j : ℝ) ∧ (j : ℝ) < 1 := by
      rcases hOrient i with h | h <;> rw [h] at hj <;>
        constructor <;> linarith only [hp.1, hp.2, hq.1, hq.2, hj]
    have hlo : (-1 : ℤ) < j := by exact_mod_cast hInteger.1
    have hhi : j < 1 := by exact_mod_cast hInteger.2
    have hj0 : j = 0 := by omega
    rw [hj0, Int.cast_zero, add_zero] at hj
    rcases hOrient i with h | h <;> rw [h] at hj <;> linarith
  · intro t i j hij
    refine disjoint_left.mpr ?_
    rintro x ⟨p, rfl⟩ ⟨q, hq⟩
    have he := axial_coordinates_of_equal_points Γ f hf F hF γ hEnd hγ
      ((hr i t).trans_le hρ) ((hr j t).trans_le hρ) hq.symm
    exact hij (hRadii (mul_left_cancel₀ (ha t).1.ne' he.1))
  · intro i t s
    change infDist (conjugator γ hγ • fermiPoint _ (translationLength γ * _)) _ < ρ
    rw [conjugated_fermi_axis_distance]
    exact hr i t

variable {C : Set ℍ}

/-- Smooth isotopy extension for a finite disjoint union of circles,
specialized to an open subset of the actual surface. The circle
parametrizations are smooth immersed period-one maps, injective on one
half-open period, with disjoint images. Identify the compact embedded
submanifold with its image at time zero and apply Hirsch,
*Differential Topology*, §8.1, Theorem 1.3, p. 180 in the open set `O`.
The parameter paths are stationary before zero and after one, so the
compactly supported extension can be chosen smooth on all of real time. -/
def SmoothMulticurveIsotopyExtension (D : Set ℍ) : Prop :=
  ∀ {n : ℕ} (O : Set (OrbitSurface Γ)), IsOpen O →
      O ⊆ interior (imageDomain Γ D) → ∀ L : Fin n → C(ℝ × ℝ, ℍ),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p => (L i p : ℂ))) →
      (∀ i t s, deriv (fun u => (L i (t, u) : ℂ)) s ≠ 0) →
      (∀ i t, Function.Periodic (fun s => OrbitSurface.projection Γ (L i (t, s))) 1) →
      (∀ i t, InjOn (fun s => OrbitSurface.projection Γ (L i (t, s))) (Ico 0 1)) →
      (∀ t, Pairwise (fun i j => Disjoint
        (range (fun s => OrbitSurface.projection Γ (L i (t, s))))
        (range (fun s => OrbitSurface.projection Γ (L j (t, s)))))) →
      (∀ i t s, OrbitSurface.projection Γ (L i (t, s)) ∈ O) →
      (∀ i t s, t ≤ 0 → L i (t, s) = L i (0, s)) →
      (∀ i t s, 1 ≤ t → L i (t, s) = L i (1, s)) →
      ∃ A : CompactCutIsotopy Γ D, (∀ t x, x ∉ O → A.map t x = x) ∧
        ∀ (i : Fin n) (t : unitInterval) (s : ℝ),
          A.map t.val (OrbitSurface.projection Γ (L i (0, s))) =
          OrbitSurface.projection Γ (L i (t.val, s))

/-- Compress parallel copies within a prescribed open interior neighborhood
containing all trajectories. This also applies to the inward half of a cuff collar. -/
theorem exists_ambient_parallel_compression_in
    (hExtend : SmoothMulticurveIsotopyExtension Γ C)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (ρ scale : ℝ) (hScale : 0 < scale) (hScaleLe : scale ≤ 1)
    (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength γ / 2)))
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hInside : U ⊆ interior (imageDomain Γ C))
    {n : ℕ} (r phase orient : Fin n → ℝ)
    (hRadii : Function.Injective r) (hInner : ∀ i, |r i| < ρ)
    (hOrient : ∀ i, orient i = 1 ∨ orient i = -1)
    (hTrajectory : ∀ i t s, OrbitSurface.projection Γ
      (conjugator γ hγ • fermiPoint ((1 - (1 - scale) * Real.smoothTransition t) * r i)
        (translationLength γ * (phase i + orient i * s))) ∈ U) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ U → A.map t x = x) ∧
      ∀ (i : Fin n) (t : unitInterval) (s : ℝ),
        A.coverLift (t, conjugator γ hγ • fermiPoint (r i)
          (translationLength γ * (phase i + orient i * s))) =
        conjugator γ hγ • fermiPoint
          ((1 - (1 - scale) * Real.smoothTransition t.val) * r i)
          (translationLength γ * (phase i + orient i * s)) := by
  obtain ⟨L, hParam, hSmooth, hRegular, hPeriodic, hInj, hDisjoint, _⟩ :=
    exists_parallel_family_in_fermi_tube Γ f hf F hF γ hEnd hγ
      ρ scale hScale hScaleLe hρ r phase orient hRadii hInner hOrient
  have hN (i : Fin n) (t s : ℝ) : OrbitSurface.projection Γ (L i (t, s)) ∈ U := by
    rw [hParam]
    exact hTrajectory i t s
  obtain ⟨A, hFixed, hAction⟩ := hExtend U hU hInside L
    hSmooth hRegular hPeriodic hInj hDisjoint hN
    (fun i t s ht => by rw [hParam, hParam, Real.smoothTransition.zero_of_nonpos ht,
      Real.smoothTransition.zero])
    (fun i t s ht => by rw [hParam, hParam, Real.smoothTransition.one_of_one_le ht,
      Real.smoothTransition.one])
  refine ⟨A, hFixed, ?_⟩
  intro i t s
  have hStart : L i (0, s) = conjugator γ hγ • fermiPoint (r i)
      (translationLength γ * (phase i + orient i * s)) := by
    simp only [hParam, Real.smoothTransition.zero, mul_zero, sub_zero, one_mul]
  rw [← hStart, ← hParam]
  suffices (fun t : unitInterval => A.coverLift (t, L i (0, s))) =
      (fun t : unitInterval => L i (t.val, s)) from congrFun this t
  have hP : OrbitSurface.projection Γ ∘ (fun t : unitInterval => A.coverLift (t, L i (0, s))) =
      OrbitSurface.projection Γ ∘ (fun t : unitInterval => L i (t.val, s)) := by
    funext t
    exact (A.coverLift_projected t _).trans (hAction i t s)
  exact (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
    (A.coverLift.continuous.comp (continuous_id.prodMk continuous_const))
    ((L i).continuous.comp (continuous_subtype_val.prodMk continuous_const)) hP 0
    (A.coverLift_zero _)

/-- Compress parallel copies of one actual geodesic by a compact ambient
motion, with exact lifted endpoints and fixed longitudinal phases. -/
theorem exists_ambient_parallel_compression
    (hExtend : SmoothMulticurveIsotopyExtension Γ C)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (ρ scale : ℝ) (hScale : 0 < scale) (hScaleLe : scale ≤ 1)
    (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength γ / 2)))
    (hInside : thickening ρ (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) ⊆
      interior (imageDomain Γ C))
    {n : ℕ} (r phase orient : Fin n → ℝ)
    (hRadii : Function.Injective r) (hInner : ∀ i, |r i| < ρ)
    (hOrient : ∀ i, orient i = 1 ∨ orient i = -1) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ thickening ρ (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) →
        A.map t x = x) ∧
      ∀ (i : Fin n) (t : unitInterval) (s : ℝ),
        A.coverLift (t, conjugator γ hγ • fermiPoint (r i)
          (translationLength γ * (phase i + orient i * s))) =
        conjugator γ hγ • fermiPoint
          ((1 - (1 - scale) * Real.smoothTransition t.val) * r i)
          (translationLength γ * (phase i + orient i * s)) := by
  let U := thickening ρ (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ))
  apply exists_ambient_parallel_compression_in Γ hExtend f hf F hF γ hEnd hγ
    ρ scale hScale hScaleLe hρ U isOpen_thickening hInside r phase orient hRadii hInner hOrient
  intro i t s
  let a := 1 - (1 - scale) * Real.smoothTransition t
  have ha : 0 < a ∧ a ≤ 1 := by
    have hn : 0 ≤ 1 - scale := sub_nonneg.mpr hScaleLe
    have hle := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) hn
    have hnn := mul_nonneg hn (Real.smoothTransition.nonneg t)
    dsimp [a]
    constructor <;> linarith
  let p := conjugator γ hγ • fermiPoint (a * r i)
    (translationLength γ * (phase i + orient i * s))
  have hp : infDist p (range (hyperbolicAxis γ hγ)) < ρ := by
    dsimp only [p]
    rw [conjugated_fermi_axis_distance, abs_mul, abs_of_pos ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans_lt (hInner i)
  change OrbitSurface.projection Γ p ∈ U
  apply (mem_thickening_iff_infDist_lt ((range_nonempty (hyperbolicAxis γ hγ)).image _)).mpr
  change _ ∈ {x | infDist x (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) < ρ}
  rw [← projection_image_metric_tube Γ _ (range_nonempty (hyperbolicAxis γ hγ)) ρ]
  exact ⟨p, hp, rfl⟩

/-- The original smooth immersed loop has a genuine regular global
lift with one actual deck translation per written period. -/
theorem smoothClosedLoop_exists_smooth_regular_deck_lift
    (f : ClosedLoop (Space Γ C)) (hSmooth : smoothClosedLoop Γ C f) :
    ∃ (q : ℝ → ℍ) (γ : Γ),
      ContDiff ℝ (⊤ : ℕ∞) (fun t => (q t : ℂ)) ∧
      (∀ t, deriv (fun s => (q s : ℂ)) t ≠ 0) ∧
      (∀ t : unitInterval, OrbitSurface.projection Γ (q t.val) = (f.map t).val) ∧
      ∀ t : ℝ, q (t + 1) = γ • q t := by
  obtain ⟨p, hp, hpMap, hpReg⟩ := hSmooth
  have hpC : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨v, hpv, hv, _⟩ := hpReg t
    have hvC : ContinuousAt v t :=
      UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr hv.continuousAt
    exact ((OrbitSurface.continuous_projection Γ).continuousAt.comp hvC).congr hpv.symm
  obtain ⟨z, hz⟩ := OrbitSurface.projection_surjective Γ (p 0)
  let cov := OrbitSurface.projection_isCoveringMap Γ
  obtain ⟨q, ⟨_, hq⟩, _⟩ := cov.existsUnique_continuousMap_lifts ⟨p, hpC⟩ 0 z hz
  have hqProj (t : ℝ) : OrbitSurface.projection Γ (q t) = p t := congrFun hq t
  have hDeck (t : ℝ) : OrbitSurface.projection Γ (q (t + 1)) =
      OrbitSurface.projection Γ (q t) := (hqProj _).trans ((hp t).trans (hqProj _).symm)
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ (q 0) (q 1)).mp (by
    simpa only [zero_add] using (hDeck 0).symm)
  have hRegular (t : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (q s : ℂ)) t ∧
      deriv (fun s => (q s : ℂ)) t ≠ 0 := by
    obtain ⟨v, hpv, hv, hvReg⟩ := hpReg t
    have hvC : ContinuousAt v t :=
      UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr hv.continuousAt
    have hSame := hpv.eq_of_nhds
    obtain ⟨δ, hδ⟩ := (OrbitSurface.projection_eq_iff Γ (v t) (q t)).mp
      (hSame.symm.trans (hqProj t).symm)
    obtain ⟨r, hr, hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ (q t)
    have hqBall : ∀ᶠ s in 𝓝 t, q s ∈ Metric.ball (q t) r :=
      q.continuous.continuousAt (Metric.ball_mem_nhds (q t) hr)
    have hvBall : ∀ᶠ s in 𝓝 t, δ • v s ∈ Metric.ball (q t) r :=
      ((continuous_const_smul δ).continuousAt.comp hvC)
        (hδ.symm ▸ Metric.ball_mem_nhds (q t) hr)
    have hEq : (fun s => (((δ : SL(2, ℝ)) • v s : ℍ) : ℂ)) =ᶠ[𝓝 t]
      (fun s => (q s : ℂ)) := by
      filter_upwards [hpv, hqBall, hvBall] with s hpv' hq' hv'
      have he : OrbitSurface.projection Γ (δ • v s) = OrbitSurface.projection Γ (q s) :=
        (OrbitSurface.projection_smul Γ δ (v s)).trans (hpv'.symm.trans (hqProj _).symm)
      exact congrArg (fun u : Metric.ball (q t) r => ((u.val : ℍ) : ℂ))
        (hIso.injective (show OrbitSurface.projection Γ (⟨δ • v s, hv'⟩ :
          Metric.ball (q t) r).val = OrbitSurface.projection Γ (⟨q s, hq'⟩ :
          Metric.ball (q t) r).val from he))
    refine ⟨(contDiffAt_moebius_curve (δ : SL(2, ℝ)) hv).congr_of_eventuallyEq hEq.symm,?_⟩
    rw [← hEq.deriv_eq]
    exact deriv_ne_zero_moebius_curve (δ : SL(2, ℝ)) hv hvReg
  refine ⟨q,γ,contDiff_iff_contDiffAt.mpr fun t => (hRegular t).1,fun t => (hRegular t).2,
    fun t => (hqProj _).trans (hpMap t),?_⟩
  have he : OrbitSurface.projection Γ ∘ (fun t : ℝ => q (t + 1)) =
        OrbitSurface.projection Γ ∘ (fun t : ℝ => γ • q t) := by
      funext t
      exact (hDeck t).trans (OrbitSurface.projection_smul Γ γ (q t)).symm
  have hc₁ : Continuous (fun t : ℝ => q (t + 1)) := q.continuous.comp (by fun_prop)
  have hc₂ : Continuous (fun t : ℝ => γ • q t) := (continuous_const_smul γ).comp q.continuous
  exact congrFun (cov.eq_of_comp_eq hc₁ hc₂ he 0 (by simpa only [zero_add] using hγ.symm))

/-- A smooth loop on the orbit quotient has a smooth global lift whose
translation by unit time is by a single element of the actual deck group. -/
theorem smoothClosedLoop_exists_smooth_deck_lift
    (f : ClosedLoop (Space Γ C)) (hSmooth : smoothClosedLoop Γ C f) :
    ∃ (q : ℝ → ℍ) (γ : Γ),
      ContDiff ℝ (⊤ : ℕ∞) (fun t => (q t : ℂ)) ∧
      (∀ t : unitInterval, OrbitSurface.projection Γ (q t.val) = (f.map t).val) ∧
      ∀ t : ℝ, q (t + 1) = γ • q t := by
  obtain ⟨q,γ,hq,_,hProj,hDeck⟩ := smoothClosedLoop_exists_smooth_regular_deck_lift Γ f hSmooth
  exact ⟨q,γ,hq,hProj,hDeck⟩

end WP.Spectral.RelativeGeodesic
