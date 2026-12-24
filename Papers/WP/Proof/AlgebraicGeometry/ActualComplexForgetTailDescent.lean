import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailRestriction

/-! A specified geometric retraction descends a stable marked comparison to the reduced base. -/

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

open SepTree.Cutting MarkedParameter

variable {F G : StableMarkedCurveFamily S g n} {p : A ⟶ S} (a : A ⟶ F.prestable.curve)
    (c : G.prestable.curve ⟶ A)
    (ha : a ≫ F.prestable.projection = p) (hc : c ≫ p = G.prestable.projection)
    {Y : Over S} (e : (actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Y)

theorem point {x : B ⟶ S}
    (h : ∃! u : cartesianStableFamily F x ⟶ cartesianStableFamily G x, test a c ha hc x u) :
    ∃! y : B ⟶ Y.left, y ≫ Y.hom = x ∧
      pullback.fst (pullback.snd p Y.hom) y ≫ agreement a c ha e =
        pullback.fst (pullback.snd p Y.hom) y ≫ pullback.fst p Y.hom := by
  obtain ⟨u,hu,huniq⟩ := h
  let y : Over.mk x ⟶ Y := e.homEquiv.symm u
  have hy : read e y = u := e.homEquiv.apply_symm_apply _
  refine ⟨y.left,⟨Over.w y,(test_iff a c ha hc e y).mp (by rw [hy]; exact hu)⟩,?_⟩
  intro z hz
  let t : Over.mk x ⟶ Y := Over.homMk z hz.1
  have ht : t = y := e.homEquiv.injective ((huniq (read e t)
    ((test_iff a c ha hc e t).mpr hz.2)).trans hy.symm)
  exact congrArg Over.Hom.left ht

include hc in
theorem agreement_over :
    agreement a c ha e ≫ p = pullback.fst p Y.hom ≫ p := by
  have he : total F G (T := Y) (e.homEquiv (𝟙 Y)) ≫ pullback.snd G.prestable.projection Y.hom =
      pullback.snd F.prestable.projection Y.hom :=
    (show cartesianStableFamily F Y.hom ⟶ cartesianStableFamily G Y.hom from
      e.homEquiv (𝟙 Y)).hom_over
  unfold agreement diagonalRightMap
  rw [Category.assoc, Category.assoc,hc,Category.assoc,pullback.condition,
    ← Category.assoc _ (pullback.snd G.prestable.projection _),he,
    ← Category.assoc,fibreMap_snd,pullback.condition]

set_option maxHeartbeats 1400000 in
-- Evaluate the closed comparison condition on the representative of the finite diagonal.
theorem compare [IsReduced S] [Flat p] [LocallyOfFinitePresentation p] [GeometricallyReduced p]
    [IsSeparated p] (b : S ⟶ k) (hr : 2 < 2 * g + n)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : pt K ⟶ S),
      ∃! u : cartesianStableFamily F x ⟶ cartesianStableFamily G x, test a c ha hc x u) :
    Nonempty (F ⟶ G) := by
  obtain ⟨Y,⟨r⟩,hp,_,hu,_⟩ := exists_actualStableFiniteDiagonal F G b hr
  obtain ⟨y,hy,_⟩ := compare_over Y.hom (pullback.snd p Y.hom) _ _
    (agreement_over a c ha hc r) (fun K _ _ x => point a c ha hc r (h K x))
  let u := read r (x := 𝟙 S) (Over.homMk y hy)
  exact ⟨(cartesianStableFamilyIdentity.app F).inv ≫ u ≫
    (cartesianStableFamilyIdentity.app G).hom⟩

end Tail


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
