import Papers.WP.Proof.Spectral.Cheeger.CompactlySupportedLineShrink
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiCylinder
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiRadialMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalPlacement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Instances.AddCircle.Real

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set Metric _root_.Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.FermiCollar

/-- All radii whose full circles stay in an open region form an open set. -/
theorem isOpen_actualFermiRadialSet (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (ρ : ℝ)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) :
    IsOpen {r : ℝ | |r| < ρ ∧ ∀ s, actualFermiCylinder Γ γ hγ (r, s) ∈ U} := by
  let ell := translationLength (γ : SL(2, ℝ))
  let : Fact (0 < ell) := ⟨translationLength_pos γ hγ⟩
  let V : Set (ℝ × AddCircle ell) := (actualFermiCylinder Γ γ hγ) ⁻¹' U
  have hV : IsOpen V := hU.preimage (actualFermiCylinder Γ γ hγ).continuous
  rw [isOpen_iff_mem_nhds]
  rintro r ⟨hr, hCircles⟩
  have hSub : {r} ×ˢ (univ : Set (AddCircle ell)) ⊆ V := by
    rintro ⟨x, a⟩ ⟨hx, _⟩
    rcases mem_singleton_iff.mp hx with rfl
    exact hCircles a
  obtain ⟨I, J, hI, _, hrI, hJ, hIJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hV hSub
  have hB : IsOpen {u : ℝ | |u| < ρ} := isOpen_lt continuous_abs continuous_const
  refine mem_of_superset ((hB.inter hI).mem_nhds ⟨hr, hrI rfl⟩) ?_
  rintro u ⟨hu, huI⟩
  exact ⟨hu, fun a => hIJ ⟨huI, hJ (mem_univ a)⟩⟩

/-- Shrink the original signed radii through the original smooth scale.
The support consists of radii whose entire physical circles are in U. -/
theorem exists_actualFermiRadialTrackMotion
    (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (ρ scale : ℝ) (hScale : 0 < scale) (hScaleLe : scale ≤ 1)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U)
    {n : ℕ} (r phase orient : Fin n → ℝ)
    (hInner : ∀ i, |r i| < ρ)
    (hOrient : ∀ i, orient i = 1 ∨ orient i = -1)
    (hTrajectory : ∀ i t s, OrbitSurface.projection Γ
      (conjugator γ hγ • fermiPoint ((1 - (1 - scale) * Real.smoothTransition t) * r i)
        (translationLength γ * (phase i + orient i * s))) ∈ U) :
    ∃ (F : ℝ → ℝ ≃ₜ ℝ) (S : Set ℝ),
      F 0 = Homeomorph.refl ℝ ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2) ∧
      (∀ t, ContDiff ℝ (⊤ : ℕ∞) ((F t).symm : ℝ → ℝ)) ∧
      IsCompact S ∧ S ⊆ {r : ℝ | |r| < ρ ∧ ∀ s, actualFermiCylinder Γ γ hγ (r, s) ∈ U} ∧
      (∀ t x, x ∉ S → F t x = x) ∧
      ∀ i t, F t (r i) = (1 - (1 - scale) * Real.smoothTransition t) * r i := by
  let ell := translationLength (γ : SL(2, ℝ))
  have he : ell ≠ 0 := (translationLength_pos γ hγ).ne'
  let a (t : ℝ) := 1 - (1 - scale) * Real.smoothTransition t
  have ha (t : ℝ) : scale ≤ a t ∧ a t ≤ 1 := by
    have hsc : 0 ≤ 1 - scale := sub_nonneg.mpr hScaleLe
    have hl := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) hsc
    have hnonneg := mul_nonneg hsc (Real.smoothTransition.nonneg t)
    constructor <;> dsimp [a] <;> linarith
  have hp (t : ℝ) : 0 < a t := hScale.trans_le (ha t).1
  have ha0 : a 0 = 1 := by simp [a, Real.smoothTransition.zero]
  have ha1 : a 1 = scale := by simp [a, Real.smoothTransition.one]
  let V : Set ℝ := {u : ℝ | |u| < ρ ∧ ∀ s, actualFermiCylinder Γ γ hγ (u, s) ∈ U}
  have hV := isOpen_actualFermiRadialSet Γ γ hγ ρ U hU
  let K : Set ℝ := ⋃ i : Fin n, (fun t : ℝ => a t * r i) '' unitInterval
  have haSmooth : ContDiff ℝ (⊤ : ℕ∞) a := by
    have hTime : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
    dsimp [a]
    fun_prop
  have hCont (i : Fin n) : Continuous (fun t : ℝ => a t * r i) :=
    haSmooth.continuous.mul continuous_const
  have hK : IsCompact K := isCompact_iUnion fun i => isCompact_Icc.image (hCont i)
  have hKV : K ⊆ V := by
    intro u hu
    obtain ⟨i, ht⟩ := mem_iUnion.mp hu
    obtain ⟨t, _, rfl⟩ := ht
    constructor
    · rw [abs_mul, abs_of_pos (hp t)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha t).2).trans_lt (hInner i)
    · intro b
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective b
      have ho : orient i ≠ 0 := (hOrient i).elim (by rintro t; rw [t]; norm_num)
        (by rintro t; rw [t]; norm_num)
      have hsolve : ell * (phase i + orient i * ((s / ell - phase i) / orient i)) = s := by
        rw [mul_div_cancel₀ _ ho, add_sub_cancel, mul_div_cancel₀ _ he]
      rw [actualFermiCylinder_apply]
      have hTrack := hTrajectory i t ((s / ell - phase i) / orient i)
      change OrbitSurface.projection Γ (conjugator γ hγ • fermiPoint (a t * r i)
        (ell * (phase i + orient i * ((s / ell - phase i) / orient i)))) ∈ U at hTrack
      rwa [hsolve] at hTrack
  let d (t : ℝ) := Real.log (a t)
  have hd : ContDiff ℝ (⊤ : ℕ∞) d := haSmooth.log (fun t => (hp t).ne')
  have hd0 : d 0 = 0 := by simp [d, ha0]
  have hD : 0 ≤ -Real.log scale := neg_nonneg.mpr (Real.log_nonpos hScale.le hScaleLe)
  have hBound (t : ℝ) : d t ∈ Icc (-(-Real.log scale)) 0 := by
    exact ⟨by simpa only [neg_neg] using Real.log_le_log hScale (ha t).1,
      Real.log_nonpos (hp t).le (ha t).2⟩
  obtain ⟨F, S, hF0, hF, hFinv, hS, hSV, hFix, hExact⟩ :=
    exists_compactly_supported_line_shrink K V hK hV hKV d hd hd0 hD hBound
  refine ⟨F, S, hF0, hF, hFinv, hS, hSV, hFix, fun i t => ?_⟩
  have hexp : Real.exp (d t) = a t := Real.exp_log (hp t)
  change F t (r i) = a t * r i
  rw [← hexp]
  apply hExact
  rw [hexp]
  intro x hx
  apply mem_iUnion.mpr
  refine ⟨i, ?_⟩
  have hRange : uIcc (r i) (scale * r i) ⊆
      (fun v : ℝ => a v * r i) '' unitInterval := by
    simpa only [ha0, ha1, one_mul, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      (intermediate_value_uIcc (f := fun v : ℝ => a v * r i)
        (a := (0 : ℝ)) (b := (1 : ℝ)) (hCont i).continuousOn)
  apply hRange
  by_cases hr : 0 ≤ r i
  · have hs : scale * r i ≤ a t * r i := mul_le_mul_of_nonneg_right (ha t).1 hr
    have ha' : a t * r i ≤ r i := mul_le_of_le_one_left hr (ha t).2
    rw [uIcc_of_ge ha'] at hx
    rw [uIcc_of_ge (hs.trans ha')]
    exact ⟨hs.trans hx.1, hx.2⟩
  · have hs : a t * r i ≤ scale * r i := mul_le_mul_of_nonpos_right (ha t).1 (le_of_not_ge hr)
    have ha' : r i ≤ a t * r i := by
      simpa only [one_mul] using mul_le_mul_of_nonpos_right (ha t).2 (le_of_not_ge hr)
    rw [uIcc_of_le ha'] at hx
    rw [uIcc_of_le (ha'.trans hs)]
    exact ⟨hx.1, hx.2.trans hs⟩

end WP.Spectral.RelativeGeodesic

noncomputable section
set_option autoImplicit false

open Filter Set Metric Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- Compress the actual Fermi parallels by a supported radial motion. The
lifted equation keeps the original longitudinal phases and orientations. -/
theorem exists_ambient_parallel_compression_proved
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (ρ scale : ℝ) (hScale : 0 < scale) (hScaleLe : scale ≤ 1)
    (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength γ / 2)))
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hInside : U ⊆ interior (imageDomain Γ C))
    {n : ℕ} (r phase orient : Fin n → ℝ)
    (_hRadii : Function.Injective r) (hInner : ∀ i, |r i| < ρ)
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
  obtain ⟨move, S, hZero, hSmooth, hInv, hS, hSub, hOut, hExact⟩ :=
    exists_actualFermiRadialTrackMotion Γ γ hγ ρ scale hScale hScaleLe U hU
      r phase orient hInner hOrient hTrajectory
  have hSρ : S ⊆ {u : ℝ | |u| < ρ} := fun _ hu => (hSub hu).1
  have hSInside (u : ℝ) (hu : u ∈ S) (s : ℝ) :
      OrbitSurface.projection Γ (conjugator γ hγ • fermiPoint u s) ∈ interior (imageDomain Γ C) := by
    apply hInside
    rw [← actualFermiCylinder_apply Γ γ hγ u s]
    exact (hSub hu).2 _
  obtain ⟨A, hFix, hAction⟩ := exists_actual_fermi_radial_motion
    (C := C) Γ f hf F hF γ hEnd hγ ρ hρ S hS hSρ hSInside move hZero hSmooth hInv hOut
  refine ⟨A, ?_, ?_⟩
  · intro t x hx
    apply hFix t x
    rintro ⟨⟨u, s⟩, ⟨hu, _⟩, rfl⟩
    exact hx ((hSub hu).2 s)
  · intro i t s
    let angular := translationLength γ * (phase i + orient i * s)
    let z := conjugator γ hγ • fermiPoint (r i) angular
    let a (v : ℝ) := 1 - (1 - scale) * Real.smoothTransition v
    let path (v : unitInterval) : ℍ := conjugator γ hγ • fermiPoint (a v.val * r i) angular
    change A.coverLift (t, z) = path t
    have hPathC : Continuous path := by
      have ha : Continuous (fun v : unitInterval => a v.val * r i) := by
        dsimp [a]
        fun_prop
      exact (continuous_const_smul (conjugator γ hγ)).comp
        (fermiChart.symm.continuous.comp (ha.prodMk continuous_const))
    have hProj : OrbitSurface.projection Γ ∘ (fun v : unitInterval => A.coverLift (v, z)) =
        OrbitSurface.projection Γ ∘ path := by
      funext v
      rw [Function.comp_apply, A.coverLift_projected, Function.comp_apply]
      change A.map v.val (OrbitSurface.projection Γ (conjugator γ hγ • fermiPoint (r i) angular)) =
        OrbitSurface.projection Γ (conjugator γ hγ • fermiPoint (a v.val * r i) angular)
      rw [hAction v.val (r i) angular (hInner i), hExact i v.val]
    have hStart : path 0 = z := by
      simp only [path, a, z, show ((0 : unitInterval) : ℝ) = 0 from rfl,
        Real.smoothTransition.zero, mul_zero,
        sub_zero, one_mul]
    have hLift := (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
      (A.coverLift.continuous.comp (continuous_id.prodMk continuous_const))
      hPathC hProj 0 ((A.coverLift_zero z).trans hStart.symm)
    exact congrFun hLift t

end WP.Spectral.RelativeGeodesic
