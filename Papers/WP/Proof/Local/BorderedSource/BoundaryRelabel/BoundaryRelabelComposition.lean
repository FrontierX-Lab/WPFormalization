import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeMeasureSpecialCases
import Mathlib.GroupTheory.Perm.Sign

/-! Composition retains both the original WP measure and the represented
PSL group. For boundary relabelling it therefore suffices to verify the
actual transpositions. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (S : ClassicalBorderedSlices W)
  (g n : ℕ) (hs : WP.Stable g n)

local notation "P" => (W.typeData g n hs).referencePeripheral
local notation "F" => (S.typeSource g n hs)

/-- The same original measured moduli equivalence and represented-image
property for two specified ordered boundary tuples. -/
def BoundaryRelabelBetween (L M : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (hM : ∀ i, 0 ≤ M i) : Prop :=
  ∃ e : G.Moduli g n L ≃ᵐ G.Moduli g n M,
    MeasurePreserving e (G.wpMeasure g n L) (G.wpMeasure g n M) ∧
    ∀ (rho : BorderedWP.MarkedRepresentation P L) (tau : BorderedWP.MarkedRepresentation P M),
      e ((F).toOriginal L hL (BorderedWP.toModuli rho)) =
        (F).toOriginal M hM (BorderedWP.toModuli tau) →
      ∃ C : PSL2, (BorderedWP.markedImage rho).val.group.map (MulAut.conj C).toMonoidHom =
        (BorderedWP.markedImage tau).val.group

/-- The represented-image property composes on the same three original
slices because every actual intermediate point has a marked representative. -/
theorem boundaryRelabelBetween_trans {L M N : Fin n → ℝ}
    {hL : ∀ i, 0 ≤ L i} {hM : ∀ i, 0 ≤ M i} {hN : ∀ i, 0 ≤ N i}
    (h₀ : BoundaryRelabelBetween W S g n hs L M hL hM)
    (h₁ : BoundaryRelabelBetween W S g n hs M N hM hN) :
    BoundaryRelabelBetween W S g n hs L N hL hN := by
  obtain ⟨e,hE,hGroups₀⟩ := h₀
  obtain ⟨f,hF,hGroups₁⟩ := h₁
  refine ⟨e.trans f,hF.comp hE,fun rho tau h => ?_⟩
  let l := (F).toOriginal M hM
  let x := (F).toOriginal L hL (BorderedWP.toModuli rho)
  obtain ⟨middle,hMiddle⟩ := Quot.exists_rep (l.symm (e x))
  have he : (F).toOriginal M hM (BorderedWP.toModuli middle) = e x := by
    change l (Quot.mk _ middle) = e x
    rw [hMiddle,l.apply_symm_apply]
  have hf : f ((F).toOriginal M hM (BorderedWP.toModuli middle)) =
      (F).toOriginal N hN (BorderedWP.toModuli tau) := by
    rw [he]
    exact h
  obtain ⟨a,ha⟩ := hGroups₀ rho middle he.symm
  obtain ⟨b,hb⟩ := hGroups₁ middle tau hf
  refine ⟨b*a,?_⟩
  rw [← hb,← ha,Subgroup.map_map]
  congr 1
  ext z
  change (b*a)*z*(b*a)⁻¹ = b*(a*z*a⁻¹)*b⁻¹
  group

/-- Verifying actual boundary transpositions on the original measured
slices suffices for the exact full stable boundary relabelling target. -/
theorem stable_boundary_relabel_of_transpositions
    (hSwap : ∀ (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (i j : Fin n), i ≠ j →
      BoundaryRelabelBetween W S g n hs L (L ∘ Equiv.swap i j) hL (fun k => hL (Equiv.swap i j k))) :
    StableBoundaryRelabelTarget W S g n hs := by
  classical
  intro L hL sigma
  change BoundaryRelabelBetween W S g n hs L (L ∘ sigma) hL (fun k => hL (sigma k))
  induction sigma using Equiv.Perm.swap_induction_on' with
  | one => exact stable_boundary_relabel_of_fixed_length_tuple W S g n hs L L hL hL rfl
  | mul_swap f i j hne ih =>
    exact boundaryRelabelBetween_trans W S g n hs ih (hSwap (L ∘ f) (fun k => hL (f k)) i j hne)

#print axioms boundaryRelabelBetween_trans
#print axioms stable_boundary_relabel_of_transpositions

end WP.V5.BoundaryRelabelProposal
