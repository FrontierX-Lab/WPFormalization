import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveCoordinates
import Papers.WP.Proof.Local.CoreMarking.Geometry

/-! The ordinary marked single-curve cover is the actual unmarked
holonomy quotient with its exact curve stabilizer. It carries the same
reference-word length used by a native primitive. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.FN (GeometricMarkingChange PeripheralSystem physicalLength)
open WP.V5.Local.CoreMarking (physicalLength_conjugate physicalLength_inv)
open WP.External.HyperbolicPacking

universe u v

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ}

/-- This is the literal re-marking relation preserving the fixed
unoriented reference word. In particular basepoint changes are included. -/
def referenceCutRelation (b : Deck R.val) (ρ σ : BorderedWP.MarkedRepresentation P L) : Prop :=
  ∃ a : MulAut (Deck R.val), GeometricMarkingChange P a ∧ pslConjugateOrInverse b (a b) ∧
    ∃ g : PSL2, ∀ x : Deck R.val, σ.val.hom x = g⁻¹ * ρ.val.hom (a x) * g

/-- A fixed literal reference curve on the actual marked bordered slice. -/
def ReferenceCutCover (P : PeripheralSystem R.val n) (L : Fin n → ℝ) (b : Deck R.val) :=
  Quot (referenceCutRelation (P:=P) (L:=L) b)

def referenceCutPoint (b : Deck R.val) (ρ : BorderedWP.MarkedRepresentation P L) :
    ReferenceCutCover P L b :=
  Quot.mk _ ρ

def referenceCutForget (b : Deck R.val) : ReferenceCutCover P L b → BorderedWP.Moduli P L :=
  Quot.lift BorderedWP.toModuli (by
    rintro ρ σ ⟨a,hGeom,_,hConj⟩
    exact Quot.sound ⟨a,hGeom,hConj⟩)

/-- On the same cover, displacement length descends without a framing or
orientation choice. -/
def referenceCutLength (b : Deck R.val) : ReferenceCutCover P L b → ℝ :=
  Quot.lift (fun ρ => physicalLength (ρ.val.hom b)) (by
    rintro ρ σ ⟨a,_,⟨d,h | h⟩,g,hg⟩
    · rw [hg b,show g⁻¹ * ρ.val.hom (a b) * g = g⁻¹ * ρ.val.hom (a b) * (g⁻¹)⁻¹ by simp,
        physicalLength_conjugate,h,map_mul,map_mul,map_inv,physicalLength_conjugate]
    · rw [hg b,show g⁻¹ * ρ.val.hom (a b) * g = g⁻¹ * ρ.val.hom (a b) * (g⁻¹)⁻¹ by simp,
        physicalLength_conjugate,h,map_mul,map_mul,map_inv,map_inv,physicalLength_conjugate,
        physicalLength_inv])

/-- Once the curve belongs to the chosen reference orbit, it gives a
point of that cover over the same original moduli point and with the
same actual unoriented holonomy and physical length. The inverse
precomposition action provides the representative. -/
theorem referenceCutCover_lift_actual_curve {B : BorderedGeometry.{u,v}}
    (ρ : BorderedWP.MarkedRepresentation P L)
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))
    (M : WPSource.GeometricMarkingGroup P)
    (S : BorderedWP.InversePrecompositionAction P L M)
    (γ : B.curves.Primitive) (b : Deck R.val)
    (a : M.geometricAut)
    (hγ : pslConjugateOrInverse (a.val b) (primitiveReferenceWord ρ C γ)) :
    ∃ σ : BorderedWP.MarkedRepresentation P L,
      referenceCutForget b (referenceCutPoint b σ) = BorderedWP.toModuli ρ ∧
      referenceCutLength b (referenceCutPoint b σ) = B.curves.length γ ∧
      let w := (C.markedAxisEquiv.symm (B.curves.representative γ)).deck
      ∃ d : Deck (BorderedWP.markedImage ρ),
        (w : PSL2) = (d : PSL2) * σ.val.hom b * (d : PSL2)⁻¹ ∨
        (w : PSL2) = (d : PSL2) * (σ.val.hom b)⁻¹ * (d : PSL2)⁻¹ := by
  let σ : BorderedWP.MarkedRepresentation P L :=
    ⟨BorderedWP.precompose P L a⁻¹ ρ,S.admissible a⁻¹ ρ⟩
  have hσ (x : Deck R.val) : σ.val.hom x = ρ.val.hom (a.val x) := rfl
  let w := (C.markedAxisEquiv.symm (B.curves.representative γ)).deck
  let e := markedReferenceDeckEquiv ρ
  have hWord : ρ.val.hom (primitiveReferenceWord ρ C γ) = (w : PSL2) :=
    congrArg Subtype.val (e.apply_symm_apply w)
  refine ⟨σ,?_,?_,?_⟩
  · change BorderedWP.toModuli σ = BorderedWP.toModuli ρ
    symm
    exact Quot.sound ⟨a.val,(M.geometric_mem a.val).mp a.property,1,fun x => by simpa using hσ x⟩
  · change physicalLength (σ.val.hom b) = B.curves.length γ
    rw [hσ,(primitiveReferenceWord_length ρ C γ).2]
    obtain ⟨d,hEq | hEq⟩ := hγ
    · rw [hEq,map_mul,map_mul,map_inv,physicalLength_conjugate]
    · rw [hEq,map_mul,map_mul,map_inv,map_inv,physicalLength_conjugate,physicalLength_inv]
  · obtain ⟨d,hEq | hEq⟩ := hγ
    · refine ⟨e d,Or.inl ?_⟩
      have hd : (e d : PSL2) = ρ.val.hom d := rfl
      rw [hσ,←hWord,hd]
      simpa only [map_mul,map_inv] using congrArg ρ.val.hom hEq
    · refine ⟨e d,Or.inr ?_⟩
      have hd : (e d : PSL2) = ρ.val.hom d := rfl
      rw [hσ,←hWord,hd]
      simpa only [map_mul,map_inv] using congrArg ρ.val.hom hEq

end WP.V5.Local.BorderedSource
