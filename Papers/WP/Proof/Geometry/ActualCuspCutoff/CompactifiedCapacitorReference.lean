import Papers.WP.Proof.Geometry.ActualCuspCutoff.CompactifiedCapacitorBound
import Papers.WP.Proof.Geometry.ActualCuspCutoff.FilledSphereTopology

/-! The compact results used in the optional Section 14.5 argument and
their application to the original finite-area quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.PlanarCutoffs

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Manifold ContDiff
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.ShortCollarSelection
open WP.V5.Spectral.FilledGradient WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Geometry.ConformalNormal WP.V5.Task2.CriticalMoving WP.V5.DenseSpectral

/-- Compact uniformization and Gauss–Bonnet. The standard closed genus
identification determines the area of the round or hyperbolic metric.
A flat genus-one metric may be scaled to area one. -/
def ClassicalClosedConformalReference : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : ℕ) (A : CountableAtlas M), Nonempty (M ≃ₜ WP.Topology.StandardOrientable.model g 0) →
    ∃ w : AtlasWeight M A, SmoothWeight M w ∧
      (∀ p, -1 ≤ gaussianCurvature w p) ∧
      areaMeasure w Set.univ ≤ ENNReal.ofReal (4 * Real.pi * ((g : ℝ) + 1))

/-- Hassannezhad's dimension-two compact capacitor bound with a finite
nonatomic measure. The smooth test functions are real-valued inside ℂ.
Their energy is the coordinate Dirichlet integral for the reference
conformal class. Smooth approximation of capacity infima is absorbed into
the two positive universal constants. -/
def ClassicalCompactConformalCapacitors : Prop :=
  ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
      (A : CountableAtlas M) (w h : AtlasWeight M A), SmoothWeight M w → SmoothWeight M h →
      (∀ p, -1 ≤ gaussianCurvature h p) →
      ∀ (μ : Measure M), NullSingletonClass μ → 0 < (μ Set.univ).toReal →
      ∀ (k : ℕ), 0 < k →
        ∃ (F : Fin k → M → ℂ) (P : Fin k → Set M),
          (∀ i, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (⊤ : ℕ∞) (F i)) ∧
          Pairwise (fun i j => Disjoint (tsupport (F i)) (tsupport (F j))) ∧
          (∀ i, MeasurableSet (P i)) ∧ (∀ i, EqOn (F i) (fun _ => 1) (P i)) ∧
          (∀ i, ENNReal.ofReal (c * (μ Set.univ).toReal / (k:ℝ)) ≤ μ (P i)) ∧
          (∀ i, (∫⁻ p, ENNReal.ofReal (
            let e := A.chart (chartIndex A p)
            euclideanEnergy (F i ∘ e.symm) (e p) / pointWeight w p)
            ∂areaMeasure w) ≤
            ENNReal.ofReal (B * (1 + (areaMeasure h Set.univ).toReal / (k:ℝ))))

/-- The quantitative bound sketched in §14.5 on genuine complete finite
area surfaces. The three compact background results are visible inputs.
The filled genus, original-area test space and old form comparison are
derived on the actual same surface. -/
theorem original_complete_cusp_variational_bound
    (hCap : ∀ g, ClosedStandardBoundaryCapping g)
    (hRef : ClassicalClosedConformalReference)
    (hCapacitors : ClassicalCompactConformalCapacitors) :
    ∃ B : ℝ, 0 < B ∧
    ∀ {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
      (g j : ℕ),
      letI : DiscreteTopology C.lift.group := C.discrete
      letI : IsCancelSMul C.lift.group ℍ := C.free
      ∀ hf : OrbitSurface.area C.lift.group univ ≠ ⊤,
      geometricGenus C.lift.group hf = g →
      originalClosedVariationalLevel C.lift.group
        (ActualOperator.closedDifferentialGraph_singleValued C.lift.group) j *
          ActualPDE.surfaceArea C.lift.group univ ≤
          ENNReal.ofReal (B * ((g:ℝ) + (j:ℝ) + 1)) := by
  obtain ⟨c,D,hc,hD,cap⟩ := hCapacitors
  let B := D * (1 + 4 * Real.pi)
  have hB : 0 < B := by dsimp [B]; positivity [Real.pi_pos]
  refine ⟨2*B/c, by positivity, ?_⟩
  intro Γ n C g j
  let : DiscreteTopology C.lift.group := C.discrete
  let : IsCancelSMul C.lift.group ℍ := C.free
  intro hf hg
  let S := C.lift.group
  let hG := ActualOperator.closedDifferentialGraph_singleValued S
  have ha : 0 < (ActualPDE.surfaceArea S univ).toReal := by
    change 0 < (OrbitSurface.area S univ).toReal
    have hEuler : 0 < (negativeEuler S hf : ℝ) := by
      exact_mod_cast negativeEuler_pos S hf
    rw [geometric_gauss_bonnet S hf, ENNReal.toReal_ofReal (by positivity)]
    positivity [Real.pi_pos]
  let M := FilledPoint S
  let : MeasurableSpace M := borel _
  let : BorelSpace M := ⟨rfl⟩
  let : CompactSpace M := normal_source_filling_compact C
  let A := actualAtlas C
  let w := actualWeight C
  let μ := originalFilledArea C
  have hTopo := actual_filled_genus_of_core_genus S g (hCap g) hf hg
  obtain ⟨h,hs,hh,hm⟩ := hRef M g A hTopo
  have hmOld : 0 < (μ univ).toReal := by
    change 0 < (originalFilledArea C univ).toReal
    rwa [originalFilledArea_univ C]
  have hmReal : (areaMeasure h univ).toReal ≤ 4 * Real.pi * ((g:ℝ)+1) := by
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hm
  obtain ⟨F,P,hF,hDis,hP,hOne,hMass,hEnergy⟩ := cap M A w h
    (actualWeight_smooth C) hs hh μ (originalFilledArea_nullSingleton C) hmOld (j+1)
    (Nat.succ_pos _)
  refine original_variational_bound_of_conformal_capacitors C hG g j c B hc hB ha
    F hF hDis P hP hOne ?_ ?_
  · intro i
    have h := hMass i
    change ENNReal.ofReal (c * (originalFilledArea C univ).toReal / ((j+1 : ℕ):ℝ)) ≤
      originalFilledArea C (P i) at h
    rw [originalFilledArea_univ C, Nat.cast_add, Nat.cast_one] at h
    exact h
  · intro i
    refine (hEnergy i).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [Nat.cast_add,Nat.cast_one]
    have hk : 0 < (j:ℝ)+1 := by positivity
    have hg : 0 ≤ ((g:ℝ)+1)/((j:ℝ)+1) := by positivity
    calc
      _ ≤ D * (1 + (4 * Real.pi * ((g:ℝ)+1)) / ((j:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (le_refl 1) (div_le_div_of_nonneg_right hmReal hk.le)) hD.le
      _ ≤ B * (1 + ((g:ℝ)+1)/((j:ℝ)+1)) := by
        let r := ((g:ℝ)+1)/((j:ℝ)+1)
        have hr : 0 ≤ r := hg
        calc
          _ = D*(1+(4*Real.pi)*r) := by
            dsimp [r]
            rw [mul_div_assoc]
          _ ≤ D*((1+4*Real.pi)*(1+r)) := by
            apply mul_le_mul_of_nonneg_left _ hD.le
            nlinarith only [Real.pi_pos,hr]
          _ = _ := by dsimp [B,r]; ring

end WP.V5.Spectral.PlanarCutoffs
