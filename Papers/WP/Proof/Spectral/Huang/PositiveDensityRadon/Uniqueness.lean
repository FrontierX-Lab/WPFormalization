import Papers.WP.Proof.Spectral.Huang.PositiveDensityRadon.Weight

/-! Smooth compact tests uniquely determine the Radon measure on the
ORIGINAL open multiplier domain; no finiteness at the excluded point1. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.PositiveDensityRadon
open PositiveDensityLimit CriticalMeanProof Set MeasureTheory TopologicalSpace
open scoped _root_.Topology CompactlySupported

lemma locally_finite_measure_eq_of_multiplier_tests
    (mu nu : Measure AboveOne) [IsLocallyFiniteMeasure mu] [IsLocallyFiniteMeasure nu]
    (hTests : ∀ phi : MultiplierTest,(∫ x : AboveOne,phi x ∂mu)=(∫ x : AboveOne,phi x ∂nu)) :
    mu=nu := by
  let : LocallyCompactSpace AboveOne := isOpen_Ioi.locallyCompactSpace
  apply Measure.ext_of_iUnion_eq_univ (iUnion_compactCovering AboveOne)
  intro i
  let K := compactCovering AboveOne i
  have hK : IsCompact K := isCompact_compactCovering AboveOne i
  have hKreal : IsCompact (Subtype.val '' K : Set ℝ) := hK.image continuous_subtype_val
  have hK1 : (Subtype.val '' K : Set ℝ)⊆Ioi 1 := by rintro _ ⟨x,_hx,rfl⟩;exact x.property
  obtain ⟨chi,hchi,hone⟩ := compact_multiplier_smooth_majorant _ hKreal hK1
  have hReal := smooth_weighted_real_eq_of_tests mu nu hTests chi hchi
  have hEmb : MeasurableEmbedding (Subtype.val : AboveOne → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hWeight := hEmb.map_injective hReal
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hOne : ∀ x∈K,chi x=1 := fun x hx => hone x ⟨x,hx,rfl⟩
  calc
    mu.restrict K = (mu.withDensity (fun x : AboveOne => ENNReal.ofReal (chi x))).restrict K :=
      (restrict_weighted_eq_of_one mu chi K hKm hOne).symm
    _ = (nu.withDensity (fun x : AboveOne => ENNReal.ofReal (chi x))).restrict K := by rw [hWeight]
    _ = nu.restrict K := restrict_weighted_eq_of_one nu chi K hKm hOne

/-- Complete positive smooth-test RMK realization and uniqueness, proved
from Mathlib rather than introduced as a classical assumption. -/
theorem positive_smooth_functional_unique_radon (L : MultiplierTest →ₗ[ℝ] ℝ)
    (hL : ∀ phi : MultiplierTest,(∀ x : ℝ,0≤phi x)→0≤L phi) :
    ∃! mu : Measure AboveOne,mu.Regular ∧ IsLocallyFiniteMeasure mu ∧
      ∀ phi : MultiplierTest,(∫ x : AboveOne,phi x ∂mu)=L phi := by
  obtain ⟨mu,hmu,hmuLocal,hmuTest⟩ := positive_smooth_functional_has_radon L hL
  refine ⟨mu,⟨hmu,hmuLocal,hmuTest⟩,?_⟩
  intro nu hnu
  let : IsLocallyFiniteMeasure mu := hmuLocal
  let : IsLocallyFiniteMeasure nu := hnu.2.1
  apply locally_finite_measure_eq_of_multiplier_tests nu mu
  intro phi
  exact (hnu.2.2 phi).trans (hmuTest phi).symm

end WP.V5.Spectral.PositiveDensityRadon
