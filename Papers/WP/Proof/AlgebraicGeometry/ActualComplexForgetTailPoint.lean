import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailTransition

/-! Computing tail-frame values on the complex points of a closed comparison chart. -/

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

abbrev model : StableMarkedCurveFamily k 0 3 := cartesianStableFamily three (𝟙 k)

variable (M : StableMarkedCurveFamily A g n)
    (w : S ⟶ A) (x : B ⟶ S) (y : B ⟶ A) (e : x ≫ w = y)

def stage (e : x ≫ w = y) :
    cartesianStableFamily (cartesianStableFamily M w) x ≅ cartesianStableFamily M y :=
  (cartesianStableFamilyComposition w x).app M ≪≫
    eqToIso (congrArg (cartesianStableFamily M) e)

theorem stage_fst :
    (stage M w x y e).hom.iso.hom ≫ pullback.fst M.prestable.projection y =
    pullback.fst (cartesianStableFamily M w).prestable.projection x ≫
      pullback.fst M.prestable.projection w := by
  subst y
  exact iteratedPullbackIso_fst _ _ _

theorem stage_inv :
    (stage M w x y e).inv.iso.hom ≫
      pullback.fst (cartesianStableFamily M w).prestable.projection x ≫
      pullback.fst M.prestable.projection w = pullback.fst M.prestable.projection y := by
  subst y
  change (iteratedPullbackIso M.prestable.projection w x).inv ≫
    pullback.fst (pullback.snd M.prestable.projection w) x ≫
    pullback.fst M.prestable.projection w = _
  rw [← iteratedPullbackIso_fst,Iso.inv_hom_id_assoc]

variable {M : StableMarkedCurveFamily A g (n + 1)} {F : StableMarkedCurveFamily S g n}
    {t : Fin n} {p : Fin (n + 1)} {q : Fin 3}
    {v : S ⟶ k} {w : S ⟶ A} (H : Split F t (cartesianStableFamily three v)
      (cartesianStableFamily M w))
    {z : Point S} {y : Point A} (hz : z ≫ w = y) (hv : z ≫ v = 𝟙 k)

def Split.evaluate (hz : z ≫ w = y) (hv : z ≫ v = 𝟙 k) :
    Split (cartesianStableFamily F z) t model (cartesianStableFamily M y) :=
  (H.pull z).transfer (𝟙 _) (stage three v z _ hv).inv (stage M w z y hz).hom

def link (hv : z ≫ v = 𝟙 k) :
    model.prestable.curve ⟶ (cartesianStableFamily three v).prestable.curve :=
  (stage three v z _ hv).inv.iso.hom ≫
    pullback.fst (cartesianStableFamily three v).prestable.projection z

theorem bridge_mark (q : Fin 3) :
    model.prestable.marks q ≫ link hv =
      z ≫ (cartesianStableFamily three v).prestable.marks q := by
  unfold link
  rw [← Category.assoc,show model.prestable.marks q ≫ _ = _ from
    (stage three v z _ hv).inv.marks q]
  exact cartesianMarks_fst _ _ _ (cartesianStableFamily three v).prestable.section_eq q

theorem bridge_fst :
    link hv ≫ pullback.fst three.prestable.projection v =
      pullback.fst three.prestable.projection (𝟙 k) := by
  rw [link,Category.assoc,stage_inv]

theorem Split.evaluate_fst :
    link hv ≫ H.j ≫ pullback.fst M.prestable.projection w =
      (H.evaluate hz hv).j ≫ pullback.fst M.prestable.projection y := by
  unfold link
  change _ = ((stage three v z _ hv).inv.iso.hom ≫
    fibreMap z H.j H.hj ≫ (stage M w z y hz).hom.iso.hom) ≫ _
  rw [Category.assoc,Category.assoc,Category.assoc,stage_fst,
    ← Category.assoc (fibreMap _ _ _),fibreMap_fst,Category.assoc]

end Tail


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
