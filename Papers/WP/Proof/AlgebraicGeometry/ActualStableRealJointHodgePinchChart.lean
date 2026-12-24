import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchNatural

/-! Project the cotangent at the image node along the actual normalization in any chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.UniversalSmoothing.GRR

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
local notation "k" => Spec (CommRingCat.of K)
local notation:max "pt " A:max => Spec (CommRingCat.of A)

namespace Pinch
variable {g n : ℕ} {C : StableMarkedCurveFamily (pt K) g (n + 2)}
    (P : Pair C) {U : Scheme.{0}} (u : P.Y ≅ U)

def toChart : conormal (P.base ≫ u.hom) ≅ conormal P.base := by
  let _ := isClosedImmersion_of_comp_eq_id P.d P.base (base_section C P)
  let e : P.base ≫ u.hom = 𝟙 _ ≫ (P.base ≫ u.hom) := (Category.id_comp _).symm
  have hp : IsPullback P.base (𝟙 _) u.hom (P.base ≫ u.hom) :=
    IsPullback.of_vert_isIso ⟨e⟩
  let w := conormalMap (P.base ≫ u.hom) P.base u.hom (𝟙 _) e
  have h : IsIso w := BaseChange.openConormalMap_isIso _ _ _ _ e hp
  exact ((Scheme.Modules.pullbackId (pt K)).app _).symm ≪≫ asIso w

theorem chart_hom :
    (toChart P u).hom = along (P.base ≫ u.hom) P.base u.hom rfl := rfl

def chartCotangent :
    conormal (P.base ≫ u.hom) ≅ markedCotangent C 0 ⊞ markedCotangent C 1 :=
  toChart P u ≪≫ originCotangent C P

theorem chart_fst :
    (chartCotangent P u).hom ≫ biprod.fst =
      along (P.base ≫ u.hom) (C.prestable.marks 0) (P.m ≫ u.hom)
        (by rw [← Category.assoc]; exact congrArg (· ≫ u.hom) P.identify_first) := by
  rw [chartCotangent,Iso.trans_hom,Category.assoc (obj := (pt K).Modules),
    origin_fst,chart_hom]
  exact along_comp _ _ _ u.hom P.m rfl P.identify_first

theorem chart_snd :
    (chartCotangent P u).hom ≫ biprod.snd =
      along (P.base ≫ u.hom) (C.prestable.marks 1) (P.m ≫ u.hom)
        (by rw [← Category.assoc]; exact congrArg (· ≫ u.hom) P.identify_second) := by
  rw [chartCotangent,Iso.trans_hom,Category.assoc (obj := (pt K).Modules),
    origin_snd,chart_hom]
  exact along_comp _ _ _ u.hom P.m rfl P.identify_second

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
