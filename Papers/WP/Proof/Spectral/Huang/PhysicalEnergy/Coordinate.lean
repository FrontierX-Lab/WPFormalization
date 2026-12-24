import Papers.WP.Proof.Spectral.Huang.ActualPrefix.MultiplierMajorant
import Papers.WP.Proof.Spectral.Huang.Mean.MultiplierWindow.Window
import Papers.WP.Proof.Spectral.V5LowEnergyCarrier
import Mathlib.Topology.Order.MonotoneContinuity

/-! The ORIGINAL physical energy includes E=0, corresponding to multiplier
a. The excluded point E=1/4 corresponds to x=1. No endpoint atom is removed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.PhysicalEnergy
open WP.V5.Task2.CriticalMoving
open CriticalCountProof CriticalMeanProof ActualMovingTests Set Filter
open scoped _root_.Topology

lemma multiplier_strictAntiOn (b : HuangBump) :
    StrictAntiOn (exceptionalMultiplier b) (Iic (1/4)) := by
  obtain ⟨C,hC,_hEndpoint⟩ := ActualPrefix.exceptionalMultiplier_coordinate b
  intro x hx y hy hxy
  change x≤1/4 at hx
  change y≤1/4 at hy
  rw [hC x,hC y]
  apply coordinate_strictMonoOn C
  · change 0≤1/4-y
    linarith [hy]
  · change 0≤1/4-x
    linarith [hx]
  · linarith

lemma multiplier_zero (b : HuangBump) : exceptionalMultiplier b 0=huangMultiplierA b := by
  obtain ⟨C,hC,hEndpoint⟩ := ActualPrefix.exceptionalMultiplier_coordinate b
  rw [hC,sub_zero,coordinate_quarter,hEndpoint]

lemma multiplier_quarter (b : HuangBump) : exceptionalMultiplier b (1/4)=1 :=
  MultiplierWindow.multiplier_at_edge b

abbrev MultiplierBand (b : HuangBump) := {x : ℝ // x∈Ioc 1 (huangMultiplierA b)}

def energyMultiplier (b : HuangBump) (E : ActualOperator.LowEnergy) : MultiplierBand b :=
  ⟨exceptionalMultiplier b E,
    by
      have h := multiplier_strictAntiOn b E.property.2.le (show (1/4 : ℝ)∈Iic (1/4) by norm_num [mem_Iic]) E.property.2
      simpa only [multiplier_quarter] using h,
    by
      have h := (multiplier_strictAntiOn b).antitoneOn
        (show (0 : ℝ)≤1/4 by norm_num) E.property.2.le E.property.1
      simpa only [multiplier_zero] using h⟩

lemma energyMultiplier_strictAnti (b : HuangBump) : StrictAnti (energyMultiplier b) := by
  intro E F hEF
  exact multiplier_strictAntiOn b E.property.2.le F.property.2.le hEF

lemma energyMultiplier_surjective (b : HuangBump) : Function.Surjective (energyMultiplier b) := by
  intro x
  have hx : x.val ∈ Icc (exceptionalMultiplier b (1/4)) (exceptionalMultiplier b 0) := by
    rw [multiplier_quarter,multiplier_zero]
    exact ⟨x.property.1.le,x.property.2⟩
  obtain ⟨E,hE,hEx⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ)≤1/4)
    (MultiplierWindow.multiplier_continuous b).continuousOn hx
  have hE4 : E<1/4 := by
    by_contra hn
    have he : E=1/4 := le_antisymm hE.2 (not_lt.mp hn)
    rw [he,multiplier_quarter] at hEx
    linarith [x.property.1]
  refine ⟨⟨E,hE.1,hE4⟩,?_⟩
  apply Subtype.ext
  exact hEx

/-- The order is reversed, while the underlying topological spaces retain
their ORIGINAL interval conventions [0,1/4) and (1,a]. -/
def multiplierOrderIso (b : HuangBump) : ActualOperator.LowEnergy ≃o (MultiplierBand b)ᵒᵈ :=
  StrictMono.orderIsoOfSurjective
    (fun E : ActualOperator.LowEnergy => (energyMultiplier b E : (MultiplierBand b)ᵒᵈ))
    (fun _ _ h => energyMultiplier_strictAnti b h) (energyMultiplier_surjective b)

def multiplierHomeomorph (b : HuangBump) : ActualOperator.LowEnergy ≃ₜ MultiplierBand b :=
  (multiplierOrderIso b).toHomeomorph

lemma multiplierHomeomorph_apply (b : HuangBump) (E : ActualOperator.LowEnergy) :
    (multiplierHomeomorph b E).val=exceptionalMultiplier b E := rfl

lemma multiplierHomeomorph_zero (b : HuangBump) :
    (multiplierHomeomorph b ⟨0,by constructor <;> norm_num⟩).val=huangMultiplierA b :=
  multiplier_zero b

lemma multiplierHomeomorph_inverse (b : HuangBump) (x : MultiplierBand b) :
    exceptionalMultiplier b ((multiplierHomeomorph b).symm x)=x.val := by
  exact congrArg (fun x : MultiplierBand b => x.val) ((multiplierHomeomorph b).apply_symm_apply x)

def bandToAboveOne (b : HuangBump) (x : MultiplierBand b) : AboveOne := ⟨x.val,x.property.1⟩

lemma bandToAboveOne_range (b : HuangBump) :
    Set.range (bandToAboveOne b)={x : AboveOne | x.val≤huangMultiplierA b} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property.2
  · intro hx
    exact ⟨⟨x.val,x.property,hx⟩,rfl⟩

lemma bandToAboveOne_isClosedEmbedding (b : HuangBump) :
    Topology.IsClosedEmbedding (bandToAboveOne b) := by
  have hc : Continuous (bandToAboveOne b) := by unfold bandToAboveOne;fun_prop
  have he : Topology.IsEmbedding (bandToAboveOne b) :=
    Topology.IsEmbedding.of_comp hc continuous_subtype_val Topology.IsEmbedding.subtypeVal
  refine ⟨he,?_⟩
  rw [bandToAboveOne_range]
  exact isClosed_Iic.preimage continuous_subtype_val

/-- The literal multiplier, now as a CLOSED embedding into the open ray.
Its closed image (1,a] includes the full physical zero-energy endpoint. -/
def energyToAboveOne (b : HuangBump) : ActualOperator.LowEnergy → AboveOne :=
  bandToAboveOne b ∘ multiplierHomeomorph b

lemma energyToAboveOne_apply (b : HuangBump) (E : ActualOperator.LowEnergy) :
    (energyToAboveOne b E).val=exceptionalMultiplier b E := rfl

lemma energyToAboveOne_isClosedEmbedding (b : HuangBump) :
    Topology.IsClosedEmbedding (energyToAboveOne b) :=
  (bandToAboveOne_isClosedEmbedding b).comp (multiplierHomeomorph b).isClosedEmbedding

lemma energyToAboveOne_range (b : HuangBump) :
    Set.range (energyToAboveOne b)={x : AboveOne | x.val≤huangMultiplierA b} := by
  rw [energyToAboveOne,Set.range_comp,(multiplierHomeomorph b).surjective.range_eq,image_univ,
    bandToAboveOne_range]

end WP.V5.Spectral.PhysicalEnergy
