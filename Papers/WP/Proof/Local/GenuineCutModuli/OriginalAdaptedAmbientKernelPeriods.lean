import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedCutAxisCompatibility
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedPhysicalInternalWaist
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedPhysicalPeriodKernel

/-! The native original child restriction and the measured physical
parent cuff chart have the same oriented action and exact kernel periods. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

open Set Function
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.WordMinimum WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.BoundaryRelabelProposal WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut

variable {R : CofiniteSurfaceGroup} {g n r : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (E : ReferencePants R P g) (C : MeasurablePhysicalFNCoordinates E (fun _ => 0))
  (Z : BorderedWP.ZeroSliceIdentification P) (Aut : GeometricMarkingGroup P)
  (B : BorderedWP.InversePrecompositionAction P (fun _ => 0) Aut)
  (j : Fin r ↪ Fin (pantsDimension g n))

local notation "Γ" => R.val
local notation "F" => actualReferencePantsCut R l P E
local notation "a" => fun i => E.axis (j i)
local notation "b" => nativeReferencePSLAxis Γ l ∘ ((F).classes ∘ j)
local notation "T" => referenceOrderedOrientedStabilizer Aut a
local notation "N" => referenceOrderedOrientedStabilizer Aut b
local notation "M" => BorderedWP.MarkedRepresentation P (fun _ => 0)
local notation "x" ρ:max => (C.chart (BorderedWP.toMarkedClass ρ)).val
local notation "moved" k:max ρ:max =>
  (C.chart (BorderedWP.move P _ B ((k).val.val) (BorderedWP.toMarkedClass ρ))).val
local notation "shifted" m:max ρ:max =>
  ((x ρ).1,fun d => (x ρ).2 d + ∑ i : Fin r, if j i = d then (m i : ℝ)*(x ρ).1 (j i) else 0)

include Z in
/-- The actual physical oriented stabilizer represents exactly the
original child kernel and realizes its independent integer periods. -/
theorem exists_original_adapted_ambient_kernel_periods {H : Type*} [Group H]
    (φ : N →* H) (i₀ : Fin r)
    (hNoncyc : ∀ v : Vertex Γ b, ¬IsCyclic (CutTree.componentStabilizer Γ b v))
    (hKernel : ∀ (k : N) (f : Aut.geometricAut), mappingClassOf P Aut f = k.val.val →
      (φ k = 1 ↔ ∀ v : Vertex Γ b, ∃ d : Deck Γ, ∀ w : Deck Γ, w • v = v → f.val w = d*w*d⁻¹)) :
    ∃ e : T ≃* N, (∀ k, (e k).val.val = k.val.val) ∧
      (∀ m : Fin r → ℤ, ∃ k : T, φ (e k) = 1 ∧ ∀ ρ : M, moved k ρ = shifted m ρ) ∧
      ∀ k : T, φ (e k) = 1 → ∃ m : Fin r → ℤ,
        (∀ ρ : M, moved k ρ = shifted m ρ) ∧
        ∀ l : T, φ (e l) = 1 → ∀ ρ : M, moved l ρ = shifted m ρ → k = l := by
  have hWords (i : Fin r) : pslConjugateOrInverse (a i).deck (b i).deck :=
    original_adapted_physical_word_eq_native R P l E (j i)
  obtain ⟨e,he⟩ := original_ordered_oriented_stabilizers_equiv_of_signed_words Aut a b hWords
  obtain ⟨v,hv⟩ := original_adapted_native_cut_chamber_compatibility R l P E j
  have hNon (u : Vertex Γ a) : ¬IsCyclic (CutTree.componentStabilizer Γ a u) := by
    rw [(hv u).2]
    exact hNoncyc (v u)
  have hOpen : CutTree.cutOpen Γ a = CutTree.cutOpen Γ b := by
    have h₁ := prescribedNativeTuple_cutOpen Γ l a
    have h₂ := prescribedNativeTuple_cutOpen Γ l b
    rw [original_adapted_prescribed_native_tuple R l P E j] at h₁
    rw [prescribedNativeTuple_nativeReferencePSLAxis Γ l ((F).classes ∘ j)] at h₂
    exact h₁.symm.trans h₂
  let ψ := φ.comp e.toMonoidHom
  have hK (k : T) (f : Aut.geometricAut) (hk : mappingClassOf P Aut f = k.val.val) :
      ψ k = 1 ↔ ∀ u : Vertex Γ a, ∃ d : Deck Γ, ∀ w : Deck Γ, w • u = u → f.val w = d*w*d⁻¹ := by
    exact (hKernel (e k) f (hk.trans (he k).symm)).trans
      (original_chamberwise_inner_iff_of_equal_open_cut Γ a b hOpen f.val).symm
  exact ⟨e,he,original_oriented_child_kernel_physical_periods E C Z Aut B j ψ i₀ hNon hK⟩

end WP.V5.GenuineChildCut
