import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.ObservationNormalization
import Mathlib.Analysis.InnerProductSpace.Orthonormal

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.IsometricTransplant
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.CuspObservation WP.V5.Stage1.MovingObservation
open scoped UpperHalfPlane MatrixGroups

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Real disjoint positive finite-area annuli supply the source's actual
orthonormal observation vectors; orthonormality is not assumed as a field. -/
theorem disjoint_normalized_observations_orthonormal {ι : Type*}
    (A : ι → Set (ActualPDE.Surface Γ)) (hA : ∀ i,MeasurableSet (A i))
    (hfin : ∀ i,ActualPDE.surfaceArea Γ (A i)≠⊤) (hpos : ∀ i,0<ActualPDE.surfaceArea Γ (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j))) :
    Orthonormal ℂ (fun i => normalizedObservationL2 Γ (A i) (hA i) (hfin i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl,inner_self_eq_norm_sq_to_K,
      normalizedObservationL2_norm Γ (A i) (hA i) (hfin i) (hpos i)]
    norm_num
  · rw [ite_eq_right hij]
    dsimp only [normalizedObservationL2]
    rw [L2.inner_indicatorConstLp_indicatorConstLp (hA i) (hA j) (hfin i) (hfin j),
      (Set.disjoint_iff_inter_eq_empty.mp (hdis hij))]
    simp

/-- Literal support disjointness gives the off-diagonal actual observation.
The normalization is the original normalized characteristic vector. -/
theorem observation_zero_of_disjoint_support (A : Set (ActualPDE.Surface Γ))
    (hA : MeasurableSet A) (hfin : ActualPDE.surfaceArea Γ A≠⊤)
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 (ActualPDE.surfaceArea Γ))
    (hdis : Disjoint A (tsupport f)) :
    inner ℂ (normalizedObservationL2 Γ A hA hfin) (hf.toLp f)=0 := by
  rw [actual_observation_inner_eq_integral]
  have hz : ∫ x in A,f x ∂ActualPDE.surfaceArea Γ=0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h => Set.disjoint_left.mp hdis hx h)
  rw [hz,zero_mul]

/-- The diagonal observation from actual isometric transport and the literal
pairwise support geometry supply TF=I; Kronecker observations are conclusions. -/
theorem actual_kronecker_observations {k : ℕ}
    (A : Fin k → Set (ActualPDE.Surface Γ)) (hA : ∀ i,MeasurableSet (A i))
    (hfin : ∀ i,ActualPDE.surfaceArea Γ (A i)≠⊤)
    (f : Fin k → ActualPDE.Surface Γ → ℂ) (hf : ∀ i,MemLp (f i) 2 (ActualPDE.surfaceArea Γ))
    (hdiag : ∀ i,inner ℂ (normalizedObservationL2 Γ (A i) (hA i) (hfin i)) ((hf i).toLp (f i))=1)
    (hdis : ∀ i j,i≠j → Disjoint (A i) (tsupport (f j))) :
    ∀ i j,inner ℂ (normalizedObservationL2 Γ (A i) (hA i) (hfin i)) ((hf j).toLp (f j))=
      if i=j then 1 else 0 := by
  intro i j
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl]
    exact hdiag i
  · rw [ite_eq_right hij]
    exact observation_zero_of_disjoint_support Γ (A i) (hA i) (hfin i) (f j) (hf j) (hdis i j hij)

end WP.V5.Stage1.IsometricTransplant
