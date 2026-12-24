import Papers.WP.Proof.Spectral.CriticalMatching.ReferenceCutModel.CompositeCover
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.ActualTrialTransport

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.ModelCutObservation
open Set Filter MeasureTheory
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.ReferenceCutModel WP.V5.Stage1.IsometricTransplant
open WP.V5.Stage1.LocalTrialTransport
open scoped UpperHalfPlane MatrixGroups _root_.Topology

/-- Restrict a constructed complete model map to both whole quotient sets.
This is ordinary data, not a new geometric compatibility premise. -/
def wholeModelMap (Γ H : Subgroup SL(2,ℝ)) (Φ : OrbitSurface Γ ≃ₜ OrbitSurface H) :
    (univ : Set (OrbitSurface Γ)) ≃ₜ (univ : Set (OrbitSurface H)) := Φ.sets rfl

theorem wholeModelMap_measurePreserving (Γ H : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology H] [IsCancelSMul H ℍ]
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface H)
    (hMP : MeasurePreserving Φ (OrbitSurface.area Γ) (OrbitSurface.area H)) :
    MeasurePreserving (wholeModelMap Γ H Φ) ((OrbitSurface.area Γ).comap Subtype.val)
      ((OrbitSurface.area H).comap Subtype.val) :=
  restrictedModel_measurePreserving Γ H Φ hMP univ MeasurableSet.univ

/-- The literal complete quotient formula supplies the actual inverse SL
coordinate at every point, without a local chart/result field. -/
theorem wholeModelMap_local_mobius (Γ H : Subgroup SL(2,ℝ))
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface H) (P : SL(2,ℝ))
    (hΦ : ∀ w : ℍ,Φ (OrbitSurface.projection Γ w)=OrbitSurface.projection H (P • w)) :
    LocalMobiusInverse Γ H (wholeModelMap Γ H Φ) := by
  intro w _hw
  refine ⟨P⁻¹,Filter.Eventually.of_forall ?_⟩
  intro x
  refine ⟨mem_univ _,?_⟩
  change Φ (OrbitSurface.projection Γ (P⁻¹ • x))=OrbitSurface.projection H x
  rw [hΦ,smul_inv_smul]

/-- The entire transported source set is its actual full-model image. -/
theorem wholeModelMap_transportedSet (Γ H : Subgroup SL(2,ℝ))
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface H) (A : Set (OrbitSurface Γ)) :
    transportedSet (wholeModelMap Γ H Φ) A=Φ '' A := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x.val,hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨wholeModelMap Γ H Φ ⟨x,mem_univ _⟩,⟨⟨x,mem_univ _⟩,hx,rfl⟩,rfl⟩

/-- Compact trial support is transported into the literal image of its
ORIGINAL support, not merely an unspecified open neighborhood. -/
theorem wholeModelMap_trial_support (Γ H : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology H] [IsCancelSMul H ℍ]
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface H) (u : OrbitSurface Γ → ℂ)
    (hc : HasCompactSupport u) :
    tsupport (transport (wholeModelMap Γ H Φ) (fun x => u x.val)) ⊆ Φ '' tsupport u := by
  intro x hx
  obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := transport_support (wholeModelMap Γ H Φ) _
    (restrict_compact u hc (subset_univ _)) hx
  exact ⟨y.val,tsupport_comp_subset_preimage u continuous_subtype_val hy,rfl⟩

end WP.V5.Stage1.ModelCutObservation
