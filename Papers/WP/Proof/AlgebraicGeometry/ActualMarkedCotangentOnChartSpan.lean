import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCotangentCanonicalBaseChange
import Papers.WP.Proof.Geometry.ActualIntrinsicMatchingBaseChange
import Papers.WP.Proof.Geometry.ActualGlobalConormalLineAtlas

/-! Compare the actual cotangent frames of stable charts over the scheme
of a marked isomorphism. No flatness of the two chart projections is used. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory
open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ} {B D S : Scheme.{0}}
    {F : StableMarkedCurveFamily B g n} {G : StableMarkedCurveFamily D g n}
    {p : S ⟶ B} {q : S ⟶ D}

def markedCotangentOnSpan (e : cartesianStableFamily F p ⟶ cartesianStableFamily G q)
    (i : Fin n) :
    (Scheme.Modules.pullback p).obj (markedCotangent F i) ≅
      (Scheme.Modules.pullback q).obj (markedCotangent G i) := by
  letI := stableMarkedCotangent_baseChangeMap_isIso F p i
  letI := stableMarkedCotangent_baseChangeMap_isIso G q i
  exact asIso (stableMarkedCotangent_baseChangeMap F p i) ≪≫ stableMarkedCotangent_iso e i ≪≫
    (asIso (stableMarkedCotangent_baseChangeMap G q i)).symm

def markedCotangentTransition (e : cartesianStableFamily F p ⟶ cartesianStableFamily G q)
    (i : Fin n) (r : unit B ≅ markedCotangent F i) (t : unit D ≅ markedCotangent G i) :
    Γ(S, ⊤)ˣ :=
  unitIsoCoefficient (framePullback p r ≪≫ markedCotangentOnSpan e i ≪≫
    (framePullback q t).symm)

/-- The unit is the change from the source frame to the target frame.
This identifies the whole map of the original structure modules. -/
theorem markedCotangentTransition_eval (e : cartesianStableFamily F p ⟶ cartesianStableFamily G q)
    (i : Fin n) (r : unit B ≅ markedCotangent F i) (t : unit D ≅ markedCotangent G i)
    (U : S.Opens) (a : Γ(S, U)) :
    Scheme.Modules.Hom.app ((framePullback p r).hom ≫ (markedCotangentOnSpan e i).hom ≫
      (framePullback q t).inv) U a =
    a * S.presheaf.map (homOfLE le_top).op (markedCotangentTransition e i r t : Γ(S, ⊤)) :=
  unitMapValue _ U a

end WP.AlgebraicGeometry.MarkedCurves
