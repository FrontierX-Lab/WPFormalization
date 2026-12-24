import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyOverCategory
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCartesianCoherence
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkStableFunctor

/-! Forgetting the unique point on the total category of stable marked families.
The output remembers an arbitrary section, which is allowed to pass through a node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev S := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver S g n

variable {g : ℕ} (h : 2 < 2 * g)

private def forgetObj (F : M g 1) : M g 0 where
  base := F.base
  noetherian := F.noetherian
  ground := F.ground
  family := (actualForgetOnlyMarkStableFunctor F.ground h).obj F.family

private def forgetMap {F G : M g 1} (a : F ⟶ G) : forgetObj h F ⟶ forgetObj h G where
  baseMap := a.baseMap
  totalMap := actualForgetOnlyMarkCartesianMap G.ground F.ground h G.family F.family
    a.baseMap a.totalMap a.square a.marks a.ground_eq
  ground_eq := a.ground_eq
  square := actualForgetOnlyMarkCartesianMap_cartesian G.ground F.ground h G.family F.family
    a.baseMap a.totalMap a.square a.marks a.ground_eq
  marks i := Fin.elim0 i

set_option maxRecDepth 5100 in
set_option maxHeartbeats 4800000 in
-- The composition law uses the actual common contraction on the source of both composites.
/-- Forget the only marked point and stabilize on objects and all Cartesian arrows. -/
def forgetPoint : M g 1 ⥤ M g 0 where
  obj := forgetObj h
  map a := forgetMap h a
  map_id F := by
    refine Arrow.ext (a := forgetMap h (𝟙 F)) (b := 𝟙 (forgetObj h F)) rfl ?_
    exact actualForgetOnlyMarkCartesianMap_id F.ground h F.family
  map_comp {F G H} a b := by
    refine Arrow.ext (a := forgetMap h (a ≫ b)) (b := forgetMap h a ≫ forgetMap h b) rfl ?_
    exact actualForgetOnlyMarkCartesianMap_comp H.ground G.ground h H.family G.family
      b.baseMap b.totalMap b.square b.marks b.ground_eq F.ground F.family
      a.baseMap a.totalMap a.square a.marks a.ground_eq

/-- The functor is over the identity on the underlying test schemes. -/
theorem forgetPoint_base : forgetPoint h ⋙ baseFunctor S g 0 = baseFunctor S g 1 := by
  rfl

/-- Contraction of the original total spaces, natural over every test scheme. -/
def forgetContraction : curveFunctor S g 1 ⟶ forgetPoint h ⋙ curveFunctor S g 0 where
  app F := actualForgetOnlyMarkCanonicalAffineGluedComparison F.ground F.family h
  naturality {F G} a := (actualForgetOnlyMarkCartesianMap_square G.ground F.ground h
    G.family F.family a.baseMap a.totalMap a.square a.marks a.ground_eq).symm

/-- The image section of the given mark, also at the fibres with a collapsed bridge. -/
def forgetImage : baseFunctor S g 1 ⟶ forgetPoint h ⋙ curveFunctor S g 0 where
  app F := actualForgetOnlyMarkStablePoint F.ground h F.family
  naturality {F G} a := (actualForgetOnlyMarkCartesianMap_point G.ground F.ground h
    G.family F.family a.baseMap a.totalMap a.square a.marks a.ground_eq).symm

theorem marking_forgetContraction :
    marking S g (0 : Fin 1) ≫ forgetContraction h = forgetImage h := by
  apply NatTrans.ext
  funext F
  rfl

theorem forgetImage_section (F : M g 1) :
    (forgetImage h).app F ≫ (projection S g 0).app ((forgetPoint h).obj F) = 𝟙 F.base :=
  actualForgetOnlyMarkStablePoint_section F.ground h F.family

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
