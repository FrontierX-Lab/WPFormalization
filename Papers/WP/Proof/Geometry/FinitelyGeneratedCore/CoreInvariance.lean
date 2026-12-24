import Papers.WP.Proof.Geometry.ActualCarrierNative.CarrierQuotient

/-! Invariance of the genuine original axis hull under the coherent lift. -/

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FGCore
open Set WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (l : SL2Lift Γ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem axialUnion_invariant (g : Γ) (x : ℍ) (hx : x ∈ CoreCover.axialUnion Γ) :
    (g : PSL2) • x ∈ CoreCover.axialUnion Γ := by
  obtain ⟨h, hx⟩ := mem_iUnion.mp hx
  obtain ⟨hAx, hx⟩ := mem_iUnion.mp hx
  obtain ⟨a, ha, P, hP, htr⟩ := hAx
  rw [BasedCarrier.axisSet_eq_range (h : PSL2) a ha P hP htr] at hx
  obtain ⟨t, rfl⟩ := hx
  let b : ℝ → ℍ := fun r => (g : PSL2) • a r
  have hb : Isometry b := (isometry_smul ℍ (g : PSL2)).comp ha
  let k : Γ := g * h * g⁻¹
  have hk : ∀ r, (k : PSL2) • b r = b (r + P) := by
    intro r
    change ((g : PSL2) * (h : PSL2) * (g : PSL2)⁻¹) • ((g : PSL2) • a r) =
      (g : PSL2) • a (r + P)
    rw [mul_smul, mul_smul, inv_smul_smul, htr]
  have hAxK : BasedCarrier.IsAxial (k : PSL2) := ⟨b, hb, P, hP, hk⟩
  have hm : (g : PSL2) • a t ∈ BasedCarrier.axisSet (k : PSL2) := by
    rw [BasedCarrier.axisSet_eq_range (k : PSL2) b hb P hP hk]
    exact ⟨t, rfl⟩
  exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hAxK, hm⟩⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Pure actual group-action proof, independent of the classical finite-type
input and requiring neither finite generation nor noncyclicity. -/
theorem core_invariant : ConvexDomain.Invariant l.group (CoreCover.coreDomain Γ) := by
  intro a x hx
  change (a : SL(2, ℝ)) • x ∈ CoreCover.coreDomain Γ
  rw [← CoherentLift.lift_action Γ l a x]
  exact CarrierHull.hull_map_mem (CoreCover.axialUnion Γ)
    (fun y => (l.equivalence a : PSL2) • y)
    (isometry_smul ℍ (l.equivalence a : PSL2))
    (axialUnion_invariant Γ (l.equivalence a)) hx

end WP.V5.Stage1.FGCore
