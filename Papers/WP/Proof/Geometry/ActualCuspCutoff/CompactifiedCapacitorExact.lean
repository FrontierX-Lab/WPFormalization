import Papers.WP.Proof.Geometry.ActualCuspCutoff.CompactifiedCapacitorMinmax
import Papers.WP.Proof.Geometry.ActualCuspCutoff.CompactifiedCapacitorSmooth
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenCriticalArea

/-! Capacitor test families on the same filled conformal manifold, with the
literal nonatomic original area and the exact local Dirichlet integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.PlanarCutoffs

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Manifold ContDiff _root_.Topology
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.AnchoredHull
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledGradient WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ShortCollarSelection WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.V5.DenseSpectral

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance capExactDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance capExactFree : IsCancelSMul C.lift.group ℍ := C.free
local instance capExactMeasurable : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance capExactBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- The full original finite area on the canonical filling, with zero mass
at every added cusp center. -/
def originalFilledArea : Measure (FilledPoint C.lift.group) :=
  Measure.map (oldPoint C.lift.group) (OrbitSurface.area C.lift.group)

theorem originalFilledArea_univ :
    originalFilledArea C univ = OrbitSurface.area C.lift.group univ := by
  rw [originalFilledArea, Measure.map_apply (continuous_oldPoint _).measurable
    MeasurableSet.univ, preimage_univ]

theorem originalFilledArea_nullSingleton :
    NullSingletonClass (originalFilledArea C) := by
  refine ⟨fun p => ?_⟩
  rw [originalFilledArea, Measure.map_apply (continuous_oldPoint _).measurable
    (measurableSet_singleton _)]
  by_cases hp : p ∈ range (oldPoint C.lift.group)
  · obtain ⟨q,rfl⟩ := hp
    have hpre : oldPoint C.lift.group ⁻¹' {oldPoint C.lift.group q} = {q} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      exact (oldPoint_isOpenEmbedding C.lift.group).injective.eq_iff
    rw [hpre, native_quotient_area_singleton_zero]
  · have hEmpty : oldPoint C.lift.group ⁻¹' {p} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact hp ⟨q,mem_singleton_iff.mp hq⟩
    rw [hEmpty, measure_empty]

private theorem smoothCap_squareMass_exact (F : FilledPoint C.lift.group → ℂ)
    (hF : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (⊤ : ℕ∞) F) :
    let f := F ∘ oldPoint C.lift.group
    let hf := (filled_smooth_test_restricts C F hF).2
    (∫⁻ p, ENNReal.ofReal (‖F p‖^2) ∂originalFilledArea C) =
      ENNReal.ofReal (‖hf.toLp f‖^2) := by
  intro f hf
  rw [originalFilledArea, (oldPoint_isOpenEmbedding _).measurableEmbedding.lintegral_map]
  exact WP.Spectral.RelativeGeodesic.l2_square_mass_eq (ActualPDE.surfaceArea C.lift.group) hf

/-- A family of smooth compact capacitors measured with the exact old
area gives the same trial bound on the entire original complete form.
The final Rayleigh estimate holds on all complex linear combinations. -/
theorem original_form_subspace_from_exact_filled_capacitors
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
    (k : ℕ) (a E : ℝ) (ha : 0 < a) (hE : 0 ≤ E)
    (F : Fin k → FilledPoint C.lift.group → ℂ)
    (hF : ∀ i, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (⊤ : ℕ∞) (F i))
    (hDis : Pairwise (fun i j => Disjoint (tsupport (F i)) (tsupport (F j))))
    (A : Fin k → Set (FilledPoint C.lift.group)) (hA : ∀ i, MeasurableSet (A i))
    (hOne : ∀ i, EqOn (F i) (fun _ => 1) (A i))
    (hMass : ∀ i, ENNReal.ofReal a ≤ originalFilledArea C (A i))
    (hEnergy : ∀ i, (∫⁻ p, ENNReal.ofReal (actualFilledDensity C (F i) p)
      ∂areaMeasure (actualWeight C)) ≤ ENNReal.ofReal E) :
    ∃ V : Submodule ℂ (ActualPDE.L2Space C.lift.group),
      FiniteDimensional ℂ V ∧ Module.finrank ℂ V = k ∧
        ∀ f ∈ V, ActualDualEnergy.energy C.lift.group hG f ≤
          ENNReal.ofReal ((E/a)*‖f‖^2) := by
  let S := C.lift.group
  let u := fun i => F i ∘ oldPoint S
  have hs (i : Fin k) := filled_smooth_test_restricts C (F i) (hF i)
  have hu (i : Fin k) : MemLp (u i) 2 (ActualPDE.surfaceArea S) := (hs i).2
  have hSquare (i : Fin k) : a ≤ ‖(hu i).toLp (u i)‖^2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
    refine (hMass i).trans ?_
    rw [← smoothCap_squareMass_exact C (F i) (hF i)]
    calc
      originalFilledArea C (A i) =
          ∫⁻ p, (A i).indicator (fun _ => (1 : ℝ≥0∞)) p ∂originalFilledArea C := by
        rw [lintegral_indicator (hA i), lintegral_one, Measure.restrict_apply_univ]
      _ ≤ _ := by
        apply lintegral_mono
        intro p
        by_cases hp : p ∈ A i
        · rw [indicator_of_mem hp]
          change (1:ℝ≥0∞) ≤ ENNReal.ofReal (‖F i p‖^2)
          rw [hOne i hp, norm_one, one_pow, ENNReal.ofReal_one]
        · rw [indicator_of_notMem hp]
          exact bot_le
  have h0 (i : Fin k) : (hu i).toLp (u i) ≠ 0 := by
    intro h
    have hh := hSquare i
    rw [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
    exact ha.not_ge hh
  have hSupport (i : Fin k) : tsupport (u i) ⊆ oldPoint S ⁻¹' tsupport (F i) := by
    apply closure_minimal _ ((isClosed_tsupport (F i)).preimage (continuous_oldPoint S))
    intro q hq
    apply subset_closure
    exact hq
  have hDis' : Pairwise (fun i j => Disjoint (tsupport (u i)) (tsupport (u j))) :=
    fun i j hij => ((hDis hij).preimage (oldPoint S)).mono (hSupport i) (hSupport j)
  let gx (i : Fin k) (p : Plane) := fderiv ℝ (planeLift S (u i)) p (1,0)
  let gy (i : Fin k) (p : Plane) := fderiv ℝ (planeLift S (u i)) p (0,1)
  have hWeak (i : Fin k) : IsWeakGradient S (u i) (gx i) (gy i) :=
    actual_C1_plane_weak_gradient S (u i) (actual_smooth_plane_C1 S (u i) (hs i))
  apply original_form_subspace_of_disjoint_gradients S hG u hu h0 hDis' gx gy hWeak (E/a)
    (div_nonneg hE ha.le)
  intro i
  rw [← weakEnergy_eq_gradientEnergy S (hWeak i),
    ← ApprovedClassical.actual_form_dictionary S hG (u i) (hu i)]
  have hNative := (original_form_and_mass_of_smooth_filled_test C hG (F i) (hF i)
    (1/4) (by norm_num) le_rfl).1
  have hScale : E ≤ (E/a) * ‖(hu i).toLp (u i)‖^2 := by
    calc
      E = (E/a)*a := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hSquare i) (div_nonneg hE ha.le)
  exact hNative.le.trans ((hEnergy i).trans (ENNReal.ofReal_le_ofReal hScale))

end WP.V5.Spectral.PlanarCutoffs
