import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRelativeChamberMarking
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberRestriction
import Papers.WP.Proof.Local.BorderedWP.QuotientAction

/-! Restriction of an actual marked parent holonomy commutes with the
original child outer action, on the literal physical child slice. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 800000

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal

variable {R S : CofiniteSurfaceGroup} {r m : ℕ} (a : Fin r → PSLAxis R.val)
  (Q : PeripheralSystem S.val m) (N : GeometricMarkingGroup Q)
  (v : Vertex R.val a) (J : Deck S.val ≃* componentStabilizer R.val a v)
  (f : MulAut (Deck R.val)) (E : Vertex R.val a ≃ Vertex R.val a)
  (hE : ∀ (b : Deck R.val) (c : Vertex R.val a), E (b • c) = f b • E c)
  (d : Deck R.val) (hd : E v = d • v)

local notation "H" => componentStabilizer R.val a v
local notation "u" => originalRelativeChamberMarking R.val a f E hE v d hd
local notation "i" => (H).subtype.comp J.toMonoidHom

/-- The actual mixed child restriction is equivariant for inverse
precomposition by the original ambient and relative child markings. -/
theorem original_child_marked_class_restriction_equivariant {L : Fin m → ℝ}
    (C : BorderedWP.InversePrecompositionAction Q L N)
    (g : N.geometricAut) (hg : g.val = (J.trans u).trans J.symm)
    (ρ : Representation R) (x y : BorderedWP.MarkedRepresentation Q L)
    (hx : x.val = restrictMarkedHolonomy i ρ)
    (hy : y.val = restrictMarkedHolonomy i ⟨ρ.hom.comp f.symm.toMonoidHom⟩) :
    BorderedWP.toMarkedClass y =
      BorderedWP.move Q L C (mappingClassOf Q N g) (BorderedWP.toMarkedClass x) := by
  rw [BorderedWP.move,C.on_representatives]
  apply Quot.sound
  refine ⟨(ρ.hom (f.symm d))⁻¹,fun b => ?_⟩
  change x.val.hom (g.val.symm b) =
    (ρ.hom (f.symm d))⁻¹⁻¹ * y.val.hom b * (ρ.hom (f.symm d))⁻¹
  rw [hx,hy,inv_inv]
  let w := (u).symm (J b)
  have hInv : J (g.val.symm b) = w := by
    have hRead (t : Deck S.val) : J (g.val t) = (u) (J t) := by
      rw [hg]
      simp only [MulEquiv.trans_apply,J.apply_symm_apply]
    apply (u).injective
    change (u) (J (g.val.symm b)) = (u) ((u).symm (J b))
    rw [(u).apply_symm_apply,←hRead,g.val.apply_symm_apply]
  have hHol := originalRelativeChamberMarking_inverse_holonomy R.val a f E hE v d hd rfl ρ (J b)
  change ρ.hom (f.symm (J b).val) =
    (ρ.hom (f.symm d))⁻¹ * ρ.hom w.val * ρ.hom (f.symm d) at hHol
  change ρ.hom (J (g.val.symm b)).val =
    ρ.hom (f.symm d) * ρ.hom (f.symm (J b).val) * (ρ.hom (f.symm d))⁻¹
  rw [hInv,hHol]
  group

end WP.V5.Local.CutTree
