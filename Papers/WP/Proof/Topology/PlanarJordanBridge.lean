import Vendor.PlanarJordan.Schoenflies.Curve
import Papers.WP.Proof.External.PlanarJordanGeometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Complex unit-circle representation adapter for Jordan–Schönflies

The upstream library uses `EuclideanSpace ℝ (Fin 2)` and interval-parametrized
Jordan curves. This adapter proves that every continuous injection of the
actual complex unit circle gives such a curve and transports the relative
extension theorem back to the unchanged complex-plane interface.
-/

noncomputable section

namespace WP.Topology.PlanarJordanBridge

/-- A continuous injective parametrization of the actual complex unit circle
is a homeomorphism onto its image. -/
def circleImageHomeomorph (f : C(Metric.sphere (0 : ℂ) 1, ℂ))
    (hf : Function.Injective f) : Metric.sphere (0 : ℂ) 1 ≃ₜ Set.range f :=
  (f.continuous.isClosedEmbedding hf).toIsEmbedding.toHomeomorph

@[simp] theorem circleImageHomeomorph_coe
    (f : C(Metric.sphere (0 : ℂ) 1, ℂ)) (hf : Function.Injective f)
    (z : Metric.sphere (0 : ℂ) 1) :
    ((circleImageHomeomorph f hf z : Set.range f) : ℂ) = f z := rfl

/-- The unit-interval traversal of the actual complex unit circle. -/
def circleParam (t : ℝ) : Metric.sphere (0 : ℂ) 1 :=
  AddCircle.toCircle (t : AddCircle (1 : ℝ))

lemma continuous_circleParam : Continuous circleParam :=
  AddCircle.continuous_toCircle.comp (AddCircle.continuous_mk' (1 : ℝ))

lemma circleParam_closes : circleParam 0 = circleParam 1 := by
  unfold circleParam
  congr 1
  exact (AddCircle.coe_period (1 : ℝ)).symm

lemma circleParam_injOn : Set.InjOn circleParam (Set.Ico 0 1) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  intro x hx y hy h
  have hxy := AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero h
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (by simpa using hx) (by simpa using hy)).mp hxy

lemma circleParam_surjOn : Set.SurjOn circleParam unitInterval Set.univ := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  intro z _
  obtain ⟨w, hw⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective z
  have hw' : AddCircle.toCircle w = z := by
    simpa only [AddCircle.homeomorphCircle_apply] using hw
  obtain ⟨t, ht, rfl⟩ := by
    simpa only [Set.mem_image] using
      (AddCircle.coe_image_Ico_eq (1 : ℝ) 0 ▸ Set.mem_univ w)
  refine ⟨t, ⟨ht.1, ?_⟩, hw'⟩
  simpa using ht.2.le

/-- The actual Euclidean coordinate homeomorphism used by the upstream library. -/
def complexPlaneHomeomorph : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph

/-- Every continuous injective parametrization of the complex unit circle
is a Jordan curve in the upstream interval-parametrized sense. -/
theorem isJordanCurve_range (g : C(Metric.sphere (0 : ℂ) 1, Schoenflies.Plane))
    (hg : Function.Injective g) : Schoenflies.IsJordanCurve (Set.range g) := by
  refine ⟨fun t => g (circleParam t), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (g.continuous.comp continuous_circleParam).continuousOn
  · rw [circleParam_closes]
  · intro s hs t ht h
    exact circleParam_injOn hs ht (hg h)
  · ext z
    constructor
    · rintro ⟨t, _, rfl⟩
      exact ⟨circleParam t, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨t, ht, htz⟩ := circleParam_surjOn (Set.mem_univ z)
      exact ⟨t, ht, congrArg g htz⟩

/-- Representation adapter from the upstream relative extension theorem to
our exact interface. The argument is the upstream theorem, not a proof of its
existence. The final implementation must apply this adapter to the fully
audited concrete upstream proof. -/
theorem classics_of_jordan_schoenflies
    (extend : ∀ {C C' : Set Schoenflies.Plane}, Schoenflies.IsJordanCurve C →
      Schoenflies.IsJordanCurve C' → ∀ e : C ≃ₜ C',
      ∃ F : Schoenflies.Plane ≃ₜ Schoenflies.Plane, ∀ z : C, F z = e z) :
    WP.External.PlanarJordanGeometry.PlanarJordanClassics := by
  refine ⟨?_⟩
  intro f hf
  let E := complexPlaneHomeomorph
  let g : C(Metric.sphere (0 : ℂ) 1, Schoenflies.Plane) :=
    ⟨fun z => E z.val, E.continuous.comp continuous_subtype_val⟩
  let k : C(Metric.sphere (0 : ℂ) 1, Schoenflies.Plane) :=
    ⟨fun z => E (f z), E.continuous.comp f.continuous⟩
  have hg : Function.Injective g := E.injective.comp Subtype.val_injective
  have hk : Function.Injective k := E.injective.comp hf
  let eG := (g.continuous.isClosedEmbedding hg).toIsEmbedding.toHomeomorph
  let eK := (k.continuous.isClosedEmbedding hk).toIsEmbedding.toHomeomorph
  obtain ⟨F, hF⟩ := extend (isJordanCurve_range g hg) (isJordanCurve_range k hk)
    (eG.symm.trans eK)
  refine ⟨(E.trans F).trans E.symm, ?_⟩
  intro z
  have h := hF (eG z)
  have h' : F (E z.val) = E (f z) := by
    simpa [Homeomorph.trans_apply, eG, eK, g, k] using h
  change E.symm (F (E z.val)) = f z
  rw [h', E.symm_apply_apply]

end WP.Topology.PlanarJordanBridge
