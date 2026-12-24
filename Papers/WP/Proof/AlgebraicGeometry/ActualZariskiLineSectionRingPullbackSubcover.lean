import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRingSchemeIso
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRingSubcover

/-! Pullback of the actual coefficient rings commutes with retaining
chart indices on the original total schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X Y : Scheme.{0}} {ι κ : Type} (O : ι → X.Opens)
  (u : ∀ i j, Γ(X, O i ⊓ O j)) (f : Y ⟶ X) (r : κ → ι)

private abbrev preimages (i : ι) := f ⁻¹ᵁ O i
private abbrev pulled := actualZariskiGluedLine_restrictTransition O u f

/-- Projection to a subfamily and pullback along an actual scheme map
commute literally on all actual homogeneous section coefficients. -/
theorem actualZariskiLineSectionRing_pullback_subcover :
    (actualZariskiLineSectionRing_pullback (O ∘ r) (fun i j => u (r i) (r j)) f).comp
        (actualZariskiLineSectionRing_subcoverHom O u r) =
      (actualZariskiLineSectionRing_subcoverHom (preimages O f) (pulled O u f) r).comp
        (actualZariskiLineSectionRing_pullback O u f) := by
  apply DirectSum.ringHom_ext
  intro d x
  change actualZariskiLineSectionRing_pullback (O ∘ r) (fun i j => u (r i) (r j)) f
      (actualZariskiLineSectionRing_subcoverHom O u r
        (DirectSum.of (actualZariskiLinePowerSections O u) d x)) =
    actualZariskiLineSectionRing_subcoverHom (preimages O f) (pulled O u f) r
      (actualZariskiLineSectionRing_pullback O u f
        (DirectSum.of (actualZariskiLinePowerSections O u) d x))
  let A := O ∘ r
  let v := fun i j => u (r i) (r j)
  let B := preimages O f
  let w := pulled O u f
  let s := actualZariskiLinePowerSections_subcover O u r d x
  let t := actualZariskiLinePowerSections_pullback O u f d x
  calc
    _ = actualZariskiLineSectionRing_pullback A v f
        (DirectSum.of (actualZariskiLinePowerSections A v) d s) :=
      congrArg (actualZariskiLineSectionRing_pullback A v f)
        (actualZariskiLineSectionRing_subcoverHom_of O u r d x)
    _ = DirectSum.of (actualZariskiLinePowerSections (B ∘ r) (fun i j => w (r i) (r j))) d
        (actualZariskiLinePowerSections_subcover B w r d t) :=
      actualZariskiLineSectionRing_pullback_of A v f d s
    _ = actualZariskiLineSectionRing_subcoverHom B w r
        (DirectSum.of (actualZariskiLinePowerSections B w) d t) :=
      (actualZariskiLineSectionRing_subcoverHom_of B w r d t).symm
    _ = _ := congrArg (actualZariskiLineSectionRing_subcoverHom B w r)
      (actualZariskiLineSectionRing_pullback_of O u f d x).symm

/-- Retaining every chart with its original index acts as the identity
on the actual section ring. -/
theorem actualZariskiLineSectionRing_subcoverHom_id :
    actualZariskiLineSectionRing_subcoverHom O u (id : ι → ι) = RingHom.id _ := by
  apply DirectSum.ringHom_ext
  intro d x
  change actualZariskiLineSectionRing_subcoverHom O u (id : ι → ι)
      (DirectSum.of (actualZariskiLinePowerSections O u) d x) =
    DirectSum.of (actualZariskiLinePowerSections O u) d x
  rw [actualZariskiLineSectionRing_subcoverHom_of]
  rfl

end WP.AlgebraicGeometry
