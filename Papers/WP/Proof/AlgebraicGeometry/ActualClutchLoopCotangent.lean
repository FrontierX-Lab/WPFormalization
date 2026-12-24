import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchConormalCancellation
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingCotangent

/-! The pinching map identifies every retained cotangent line by its conormal pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)

theorem off_conormal (s : pt K ⟶ X) [IsClosedImmersion s] [IsClosedImmersion (s ≫ P.m)]
    (hs : s o ∈ P.V) :
    IsIso (conormalMap (s ≫ P.m) s P.m (𝟙 _) (Category.id_comp _).symm) := by
  have hr : Set.range s ⊆ Set.range P.V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    rwa [Subsingleton.elim x o]
  let v := IsOpenImmersion.lift P.V.ι s hr
  have hv : v ≫ P.V.ι = s := IsOpenImmersion.lift_fac _ _ _
  let _ : IsClosedImmersion (v ≫ P.V.ι) := by rw [hv]; infer_instance
  let _ := IsClosedImmersion.of_comp v P.V.ι
  let _ : IsOpenImmersion (P.V.ι ≫ P.m) := by rw [P.unchanged]; infer_instance
  have H : IsPullback v (𝟙 _) P.V.ι s :=
    IsPullback.of_vert_isIso_mono ⟨hv.trans (Category.id_comp _).symm⟩
  have J : IsPullback v (𝟙 _) (P.V.ι ≫ P.m) (s ≫ P.m) :=
    IsPullback.of_vert_isIso_mono ⟨by rw [← Category.assoc,hv,Category.id_comp]⟩
  let _ := Contract.conormal_cancel s (s ≫ P.m) P.m (Category.id_comp _).symm v P.V.ι (𝟙 _) H J
  let α := Scheme.Modules.pullbackId (pt K)
  let u := conormalMap (s ≫ P.m) s P.m (𝟙 _) (Category.id_comp _).symm
  let _ : IsIso (α.hom.app _ ≫ u) := by
    change IsIso (α.hom.app _ ≫ (𝟭 (pt K).Modules).map u)
    rw [← α.hom.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left (α.hom.app _) u

end Pinch

namespace Pinch

open ComplexEtale
variable (C : StableMarkedCurveFamily (pt K) g (n + 2))
variable (P : Pinch C.prestable.projection (C.prestable.marks 0) (C.prestable.marks 1))

def cotangent (i : Fin n) :
    markedCotangent (family C P) i ≅ markedCotangent C i.succ.succ := by
  let s := C.prestable.marks i.succ.succ
  let _ : IsClosedImmersion s := stableMarked_section_isClosedImmersion C _
  let _ : IsClosedImmersion (s ≫ P.m) := stableMarked_section_isClosedImmersion (family C P) i
  let _ := P.off_conormal s (survives C P i)
  exact ((Scheme.Modules.pullbackId (pt K)).app (conormal (s ≫ P.m))).symm ≪≫
    asIso (conormalMap (s ≫ P.m) s P.m (𝟙 _) (Category.id_comp _).symm)

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
