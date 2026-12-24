import Papers.WP.Proof.AlgebraicGeometry.ActualProperAgreementSpreading

/-! Spread isomorphisms of the actual marked families from the entire
local ring to an open neighborhood, keeping track of their total maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ} {S T V : Scheme.{0}} (F G : StableMarkedCurveFamily S g n)

local notation "p" => F.prestable.projection
local notation "q" => G.prestable.projection
local notation "H" => actualStableMarkedIsomorphismFppfSheaf F G

/-- The actual isomorphism sheaf respects both projections of a new test. -/
theorem actualMarkedIso_restrict_projection (v : T ⟶ S) (w : V ⟶ T) (z : V ⟶ S)
    (hw : w ≫ v = z) (a : cartesianStableFamily F v ⟶ cartesianStableFamily G v) :
    let b : cartesianStableFamily F z ⟶ cartesianStableFamily G z :=
      (H).obj.map (Over.homMk w hw : Over.mk z ⟶ Over.mk v).op a
    b.iso.hom ≫ pullback.fst q z =
      markedCartesianRestriction p v w z hw ≫ a.iso.hom ≫ pullback.fst q v :=
  stableMarkedPullHomRestriction_fst F G v v a w z z hw hw

/-- A marked isomorphism over the full stalk of a complex base extends
to a marked isomorphism on a neighborhood. -/
theorem actualMarkedIso_spread [IsLocallyNoetherian S]
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (hRange : 2 < 2 * g + n) (x : S)
    (a : cartesianStableFamily F (S.fromSpecStalk x) ⟶
      cartesianStableFamily G (S.fromSpecStalk x)) :
    ∃ (U : S.Opens) (hx : x ∈ U)
      (b : cartesianStableFamily F U.ι ⟶ cartesianStableFamily G U.ι),
      (H).obj.map (Over.homMk (U.fromSpecStalkOfMem x hx)
        (U.fromSpecStalkOfMem_ι x hx) : Over.mk (S.fromSpecStalk x) ⟶ Over.mk U.ι).op b = a := by
  obtain ⟨Z, ⟨E⟩, _, hfp, _, _⟩ :=
    exists_actualStableMarkedRepresentative_finitePresentation F G s hRange
  let f : Over.mk (S.fromSpecStalk x) ⟶ Z := E.homEquiv.symm a
  obtain ⟨U, hx, k, hk, hku⟩ := spread_out_of_isGermInjective' (𝟙 S) Z.hom
    (x := x) f.left ((Over.w f).trans (Category.comp_id _).symm)
  let d : Over.mk U.ι ⟶ Z := Over.homMk k (hku.trans (Category.comp_id _))
  let l : Over.mk (S.fromSpecStalk x) ⟶ Over.mk U.ι :=
    Over.homMk (U.fromSpecStalkOfMem x hx) (U.fromSpecStalkOfMem_ι x hx)
  have he : l ≫ d = f := Over.OverMorphism.ext hk.symm
  refine ⟨U, hx, E.homEquiv d, ?_⟩
  exact (E.homEquiv_comp l d).symm.trans ((congrArg E.homEquiv he).trans
    (E.homEquiv.apply_symm_apply _))

end WP.AlgebraicGeometry.MarkedCurves
