import Papers.WP.Proof.AlgebraicGeometry.ActualStableChartProduct
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveRetainedEquivalence

/-! A representative of the original isomorphism sheaf gives a universal
pair of Cartesian arrows whose base maps agree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

open MarkedParameter

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g n : ℕ} {S : Scheme.{0}} [IsLocallyNoetherian S]
    (s : S ⟶ U) (F G : StableMarkedCurveFamily S g n)

/-- Regard a stable test family as an object of the total category. -/
abbrev overGround : M g n := ⟨S, inferInstance, s, F⟩

private abbrev X := overGround s F
private abbrev Y := overGround s G
local notation "p" => F.prestable.projection
local notation "q" => G.prestable.projection

variable {P : Over S} (diagRep : (actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy P)
    {Z : M g n} (a : Z ⟶ X s F) (b : Z ⟶ Y s G)

private theorem pointOfPair (he : a.baseMap = b.baseMap) :
    ∃ u : (actualStableMarkedIsomorphismFppfSheaf F G).obj.obj (op (Over.mk a.baseMap)),
      a.square.isoPullback.hom ≫ total F G (T := Over.mk a.baseMap) u ≫
        pullback.fst q a.baseMap = b.totalMap := by
  have h : IsPullback b.totalMap Z.family.prestable.projection q a.baseMap := by
    rw [he]
    exact b.square
  let i := a.square.isoPullback.symm ≪≫ h.isoPullback
  have hi : i.hom ≫ pullback.fst q a.baseMap = a.square.isoPullback.inv ≫ b.totalMap := by
    change (a.square.isoPullback.inv ≫ h.isoPullback.hom) ≫ _ = _
    rw [Category.assoc, h.isoPullback_hom_fst]
  have hj : i.hom ≫ pullback.snd q a.baseMap = pullback.snd p a.baseMap := by
    change (a.square.isoPullback.inv ≫ h.isoPullback.hom) ≫ _ = _
    rw [Category.assoc, h.isoPullback_hom_snd]
    exact a.square.isoPullback_inv_snd
  have hm (j : Fin n) : (cartesianStableFamily F a.baseMap).prestable.marks j ≫ i.hom =
      (cartesianStableFamily G a.baseMap).prestable.marks j := by
    have hz : (cartesianStableFamily F a.baseMap).prestable.marks j ≫
        a.square.isoPullback.inv = Z.family.prestable.marks j := by
      apply a.square.hom_ext
      · rw [Category.assoc, a.square.isoPullback_inv_fst, a.marks]
        exact cartesianMarks_fst _ _ _ F.prestable.section_eq j
      · rw [Category.assoc, a.square.isoPullback_inv_snd, Z.family.prestable.section_eq]
        exact cartesianMarks_snd _ _ _ F.prestable.section_eq j
    apply pullback.hom_ext
    · rw [Category.assoc, hi, ← Category.assoc, hz, b.marks, ← he]
      exact (cartesianMarks_fst _ _ _ G.prestable.section_eq j).symm
    · rw [Category.assoc, hj]
      exact ((cartesianStableFamily F a.baseMap).prestable.section_eq j).trans
        ((cartesianStableFamily G a.baseMap).prestable.section_eq j).symm
  let u : cartesianStableFamily F a.baseMap ⟶ cartesianStableFamily G a.baseMap := ⟨i, hj, hm⟩
  exact ⟨u, (congrArg (a.square.isoPullback.hom ≫ ·) hi).trans
    (a.square.isoPullback.hom_inv_id_assoc _)⟩

abbrev diagonalRightMap
    (diagRep : (actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy P) :
    pullback p P.hom ⟶ G.prestable.curve :=
  total F G (T := P) (diagRep.homEquiv (𝟙 P)) ≫ pullback.fst q P.hom

include diagRep in
private theorem comparison_formula (f : Over.mk a.baseMap ⟶ P) :
    a.square.isoPullback.hom ≫ total F G (T := Over.mk a.baseMap) (diagRep.homEquiv f) ≫
      pullback.fst q a.baseMap =
    a.square.isoPullback.hom ≫ restriction p f ≫ diagonalRightMap F G diagRep := by
  have hr : (actualStableMarkedIsomorphismFppfSheaf F G).obj.map f.op
      (diagRep.homEquiv (𝟙 P)) = diagRep.homEquiv f := by
    rw [← diagRep.homEquiv_comp, Category.comp_id]
  rw [← hr]
  exact congrArg (a.square.isoPullback.hom ≫ ·)
    (stableMarkedPullHomRestriction_fst F G P.hom P.hom (diagRep.homEquiv (𝟙 P)) f.left
      a.baseMap a.baseMap (Over.w f) (Over.w f))

include diagRep in
theorem uniqueDiagonalPoint (he : a.baseMap = b.baseMap) :
    ∃! f : Over.mk a.baseMap ⟶ P,
      a.square.isoPullback.hom ≫ restriction p f ≫ diagonalRightMap F G diagRep = b.totalMap := by
  obtain ⟨u, hu⟩ := pointOfPair s F G a b he
  refine ⟨diagRep.homEquiv.symm u, ?_, ?_⟩
  · dsimp only
    rw [← comparison_formula s F G diagRep a, Equiv.apply_symm_apply]
    exact hu
  · intro f hf
    apply diagRep.homEquiv.eq_symm_apply.mpr
    apply MarkedParameter.ext F G (T := Over.mk a.baseMap)
    apply (cancel_epi a.square.isoPullback.hom).mp
    exact (comparison_formula s F G diagRep a f).trans (hf.trans hu.symm)

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
