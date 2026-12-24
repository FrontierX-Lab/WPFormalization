import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneUnitIdentityTransport

/-! Pulling a frame over the identity has no effect on the scalar of comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace Sections

variable {S T : Scheme.{0}} {M : S.Modules} {N : T.Modules}
    (t : T ⟶ S) (a : (Scheme.Modules.pullback t).obj M ⟶ N)
    (x : unit S ≅ M) (y : unit T ≅ N)

theorem identity_coefficient {P : S.Modules}
    (b : (Scheme.Modules.pullback (𝟙 S)).obj M ≅ P)
    (c : M ≅ P) (hc : (Scheme.Modules.pullbackId S).inv.app M ≫ b.hom = c.hom)
    (r : unit S ≅ P) :
    unitIsoCoefficient (framePullback (𝟙 _) x ≪≫ b ≪≫ r.symm) =
      unitIsoCoefficient (x ≪≫ c ≪≫ r.symm) := by
  apply Units.ext
  have h := send_generator (𝟙 S) b.hom x
  rw [send_identity, hc] at h
  exact congrArg (r.inv.app ⊤) h.symm

end Sections

end WP.AlgebraicGeometry.MarkedCurves.Deligne
