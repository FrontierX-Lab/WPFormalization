import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveWithSection

/-! The smooth-section part of the universal curve embeds fully faithfully
in the category of one-marked stable families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableCurveWithSection

variable {U : Scheme.{0}} {g : ℕ} (F G H : StableCurveWithSection U g)

private abbrev N (X : StableCurveWithSection U g) :=
  SmoothSectionNeighbourhood X.family.family.prestable.projection X.point

private def pointed (hF : N F) : PointedPrestableFamily F.family.base g 1 where
  curve := F.family.family.prestable.curve
  projection := F.family.family.prestable.projection
  proper := F.family.family.prestable.proper
  flat := F.family.family.prestable.flat
  lfp := F.family.family.prestable.lfp
  connected := F.family.family.prestable.connected
  reduced := F.family.family.prestable.reduced
  geometricFibres := F.family.family.prestable.geometricFibres
  marks _ := F.point
  section_eq _ := F.section_eq
  disjoint _ _ h := (h (Subsingleton.elim _ _)).elim
  smoothMarks _ := hF

/-- Mark the smooth section on the given stable family. Finiteness follows
by forgetting the mark on each geometric automorphism group. -/
def markSmooth (hF : N F) : StableMarkedFamilyOver U g 1 where
  base := F.family.base
  noetherian := F.family.noetherian
  ground := F.family.ground
  family := {
    prestable := pointed F hF
    stable := by
      intro K _ _ y
      let p := pullback.snd F.family.family.prestable.projection y
      let A := fibreMarks F.family.family.prestable y
      let B := fibreMarks (pointed F hF) y
      let i : MarkedFamilyIso p p B B → MarkedFamilyIso p p A A :=
        fun e => ⟨e.iso, e.hom_over, fun j => Fin.elim0 j⟩
      let _ : Finite (MarkedFamilyIso p p A A) := F.family.family.stable K y
      exact Finite.of_injective i fun _ _ he =>
        MarkedFamilyIso.ext_iso (congrArg (fun e : MarkedFamilyIso p p A A => e.iso) he) }

/-- The correspondence keeps both actual morphisms of schemes unchanged. -/
def markSmoothHomEquiv (hF : N F) (hG : N G) :
    (F ⟶ G) ≃ (F.markSmooth hF ⟶ G.markSmooth hG) where
  toFun a := ⟨a.val.baseMap, a.val.totalMap, a.val.ground_eq, a.val.square, fun _ => a.property⟩
  invFun a := ⟨⟨a.baseMap, a.totalMap, a.ground_eq, a.square, fun j => Fin.elim0 j⟩, a.marks 0⟩
  left_inv _ := Subtype.ext (StableMarkedFamilyOver.Arrow.ext rfl rfl)
  right_inv _ := StableMarkedFamilyOver.Arrow.ext rfl rfl

theorem markSmoothHomEquiv_id (hF : N F) :
    markSmoothHomEquiv F F hF hF (𝟙 F) = 𝟙 (F.markSmooth hF) :=
  StableMarkedFamilyOver.Arrow.ext rfl rfl

theorem markSmoothHomEquiv_comp (hF : N F) (hG : N G) (hH : N H) (a : F ⟶ G) (b : G ⟶ H) :
    markSmoothHomEquiv F H hF hH (a ≫ b) =
      markSmoothHomEquiv F G hF hG a ≫ markSmoothHomEquiv G H hG hH b :=
  StableMarkedFamilyOver.Arrow.ext rfl rfl

end WP.AlgebraicGeometry.MarkedCurves.StableCurveWithSection
