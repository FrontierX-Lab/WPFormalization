import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailFrame

/-! The tail comparison and the scalar calculated on an arbitrary marked isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Tail

open Scheme.IdealSheafData

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {A B C D S T U V W X : Scheme.{0}}

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open SepTree.Cutting

variable {F F' : StableMarkedCurveFamily S g n}
    {G : StableMarkedCurveFamily S g (n + 1)} {G' : StableMarkedCurveFamily S g (n + 1)}
    {D : StableMarkedCurveFamily S 0 3}
    {t : Fin n} {p : Fin (n + 1)} {q : Fin 3} (h : OnTail t p q)

theorem Split.map_natural (J : Split F t D G) (J' : Split F' t D G') (h : OnTail t p q)
    (a : G ⟶ G') (he : J'.j ≫ a.iso.inv = J.j) :
    (stableMarkedCotangent_iso a p).hom ≫ J'.map h = J.map h := by
  simp only [Split.map,stableMarkedCotangent_iso,Iso.trans_hom,Iso.symm_hom,
    asIso_hom,Iso.app_inv,Category.assoc (obj := S.Modules)]
  unfold markedCotangent
  rw [conormal_post,Forget.Derivative.align he]

variable {M : StableMarkedCurveFamily A g (n + 1)}
    {N : StableMarkedCurveFamily B g (n + 1)}
    {x : S ⟶ A} {y : S ⟶ B}
    [IsReduced (cartesianStableFamily M x).prestable.curve]
    [IsReduced (cartesianStableFamily N y).prestable.curve]
    (J : Split F t D (cartesianStableFamily M x))
    (J' : Split F' t D (cartesianStableFamily N y))
    (r : unit A ≅ markedCotangent M p) (s : unit B ≅ markedCotangent N p)
    (b : unit S ≅ markedCotangent D q)

def Split.unitAt (h : OnTail t p q) (r : unit A ≅ markedCotangent M p)
    (b : unit S ≅ markedCotangent D q) : Γ(S, ⊤)ˣ :=
  unitIsoCoefficient (b ≪≫ (J.frame h r).symm)

theorem Split.transition (a : cartesianStableFamily M x ⟶ cartesianStableFamily N y)
    (he : J'.j ≫ a.iso.inv = J.j) :
    markedCotangentTransition a p r s * J.unitAt h r b = J'.unitAt h s b := by
  rw [mul_comm,transition_induced,Split.unitAt,Split.unitAt,← unitIsoCoefficient_comp]
  apply congrArg unitIsoCoefficient
  apply Iso.ext
  apply (cancel_mono (J'.frame h s).hom).mp
  have hu : (inducedFrame M x p r ≪≫ stableMarkedCotangent_iso a p).hom ≫
      (inducedFrame N y p s).inv ≫ (J'.frame h s).hom = (J.frame h r).hom := by
    simp only [Split.frame,Iso.trans_hom,asIso_hom,Category.assoc (obj := S.Modules),
      Iso.inv_hom_id_assoc,Split.map_natural J J' h a he]
  change ((b.hom ≫ (J.frame h r).inv) ≫
    ((inducedFrame M x p r ≪≫ stableMarkedCotangent_iso a p).hom ≫
      (inducedFrame N y p s).inv)) ≫ (J'.frame h s).hom =
      (b.hom ≫ (J'.frame h s).inv) ≫ (J'.frame h s).hom
  rw [Category.assoc,Category.assoc _ _ (J'.frame h s).hom,hu,
    Category.assoc,Category.assoc,Iso.inv_hom_id,Iso.inv_hom_id]

end Tail


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
