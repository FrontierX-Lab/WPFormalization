import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedPullbackFrames

/-! The marked frame pulled to a test scheme as an actual conormal map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.IntrinsicConormalMatching.Coherence

variable {S T : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n) (p : T ⟶ S)
    (i : Fin n) (r : unit S ≅ markedCotangent F i)

theorem framePullback_hom {M : S.Modules} (e : unit S ≅ M) :
    (framePullback p e).hom = sectionImage p e.hom := rfl

theorem stable_iso_hom {F G : StableMarkedCurveFamily S g n} (e : F ⟶ G) :
    (stableMarkedCotangent_iso e i).hom =
      (Scheme.Modules.pullbackId S).inv.app (conormal (F.prestable.marks i)) ≫
        conormalMap (F.prestable.marks i) (G.prestable.marks i) e.iso.inv (𝟙 S)
          ((e.symm.marks i).trans (Category.id_comp _).symm) :=
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Deligne
