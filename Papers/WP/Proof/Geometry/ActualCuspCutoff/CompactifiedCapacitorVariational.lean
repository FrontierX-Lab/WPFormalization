import Papers.WP.Proof.Geometry.ActualCuspCutoff.CompactifiedCapacitorSpan

/-! The physical variational trial space produced by disjoint compactified
capacitors. Their plateau masses use the original cusp area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators Topology

namespace WP.V5.Spectral.PlanarCutoffs

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledWeightArea WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.V5.DenseSpectral

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- The given geometric capacities and plateaux yield the full number of
uncentered trial directions of the original complete form. -/
theorem original_form_subspace_from_filled_capacitors
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
    {k : ℕ} {I : Type*} [Fintype I] (root : FilledPoint C.lift.group)
    (F : Fin k → (sourcePointed C root).Carrier → ℝ) (L : Fin k → NNReal)
    (hF : let X := sourcePointed C root; letI : MetricSpace X := X.metric;
      ∀ i, LipschitzWith (L i) (F i))
    (hUnit : ∀ i p, F i p ∈ Icc (0:ℝ) 1)
    (hDis : Pairwise (fun i j => Disjoint (tsupport (F i)) (tsupport (F j))))
    (U : Fin k → I → Set (FilledPoint C.lift.group)) (K : Fin k → I → NNReal)
    (hU : ∀ i j, IsOpen (U i j))
    (hK : let X := sourcePointed C root; letI : MetricSpace X := X.metric;
      ∀ i j, LipschitzOnWith (K i j) (F i) (U i j))
    (hCover : ∀ i, ∀ᵐ p ∂areaMeasure (actualWeight C), ∃ j, p ∈ U i j)
    (A : Fin k → Set (FilledPoint C.lift.group)) (hA : ∀ i, MeasurableSet (A i))
    (hOne : ∀ i, EqOn (F i) (fun _ => 1) (A i))
    (t : ℝ) (ht : 0 ≤ t) :
    let S := C.lift.group
    let μ := ActualPDE.surfaceArea S
    let mass (i : Fin k) := (μ (oldPoint S ⁻¹' A i)).toReal
    (∀ i, 0 < mass i) →
    (∀ i, (∑ j : I, ENNReal.ofReal (2*(K i j : ℝ)^2) * areaMeasure (actualWeight C) (U i j)) ≤
      ENNReal.ofReal (t * mass i)) →
    ∃ V : Submodule ℂ (ActualPDE.L2Space S), FiniteDimensional ℂ V ∧ Module.finrank ℂ V = k ∧
      ∀ u ∈ V, ActualDualEnergy.energy S hG u ≤ ENNReal.ofReal (t * ‖u‖^2) := by
  intro S μ mass hMass hCost
  let u (i : Fin k) (q : ActualPDE.Surface S) := (F i (oldPoint S q) : ℂ)
  choose hu hForm hFin hLower using fun i =>
    original_form_of_filled_capacitor C hG root (F i) (L i) (hF i) (hUnit i)
      (U i) (K i) (hU i) (hK i) (hCover i) (A i) (hA i) (hOne i)
  have hNonzero (i : Fin k) : (hu i).toLp (u i) ≠ 0 := by
    intro hz
    have h := (hMass i).trans_le (hLower i)
    rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    exact (lt_irrefl 0) h
  have hSupport (i : Fin k) : tsupport (u i) ⊆ oldPoint S ⁻¹' tsupport (F i) := by
    unfold tsupport
    apply closure_minimal _ (isClosed_closure.preimage (continuous_oldPoint S))
    intro q hq
    apply subset_closure
    intro hz
    exact hq (by simp [u,hz])
  have hDis' : Pairwise (fun i j => Disjoint (tsupport (u i)) (tsupport (u j))) :=
    fun i j hij => ((hDis hij).preimage (oldPoint S)).mono (hSupport i) (hSupport j)
  let ℓ (i : Fin k) := originalRealLift S (fun q => F i (oldPoint S q))
  let gx (i : Fin k) (p : Plane) := ((lineDeriv ℝ (ℓ i) p (1,0) : ℝ) : ℂ)
  let gy (i : Fin k) (p : Plane) := ((lineDeriv ℝ (ℓ i) p (0,1) : ℝ) : ℂ)
  have hWeak (i : Fin k) : IsWeakGradient S (u i) (gx i) (gy i) :=
    filled_lipschitz_pullback_old_weakGradient C root (F i) (L i) (hF i)
  apply original_form_subspace_of_disjoint_gradients S hG u hu hNonzero hDis' gx gy hWeak t ht
  intro i
  rw [←weakEnergy_eq_gradientEnergy S (hWeak i),
    ←WP.V5.Stage1.FermiCollar.ApprovedClassical.actual_form_dictionary S hG (u i) (hu i)]
  exact ((hForm i).trans (hCost i)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hLower i) ht))

end WP.V5.Spectral.PlanarCutoffs
