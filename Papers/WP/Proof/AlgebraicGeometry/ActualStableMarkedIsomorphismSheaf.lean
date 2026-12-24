import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFppfPrestack
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedZariskiStack

/-! The diagonal of the original stable-family groupoid as a sheaf of actual marked isomorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ} {S T : Scheme.{0}} (F G : StableMarkedCurveFamily S g n)

/-- The genuine fppf sheaf of original marked isomorphisms over the original base. -/
def actualStableMarkedIsomorphismFppfSheaf :
    Sheaf (Scheme.fppfTopology.over S) (Type 0) := by
  let : (stableMarkedFamilyPseudofunctor g n).IsPrestack Scheme.fppfTopology :=
    stableMarkedFamily_isPrestack_fppf g n
  exact (stableMarkedFamilyPseudofunctor g n).sheafHom Scheme.fppfTopology F G

/-- The same original diagonal as a Zariski sheaf over the given scheme. -/
def actualStableMarkedIsomorphismZariskiSheaf :
    Sheaf (Scheme.zariskiTopology.over S) (Type 0) := by
  let : (stableMarkedFamilyPseudofunctor g n).IsStack Scheme.zariskiTopology :=
    stableMarkedFamily_isStack_zariski g n
  exact (stableMarkedFamilyPseudofunctor g n).sheafHom Scheme.zariskiTopology F G

/-- A section at the original map is an isomorphism of its two actual Cartesian families. -/
abbrev actualStableMarkedIsomorphismSheaf_section (f : T ⟶ S) :
    (actualStableMarkedIsomorphismFppfSheaf F G).obj.obj (op (Over.mk f)) ≃
      (cartesianStableFamily F f ⟶ cartesianStableFamily G f) := Equiv.refl _

/-- The actual diagonal sheaf restricts to the diagonal of the two original Cartesian families. -/
abbrev actualStableMarkedIsomorphismSheaf_cartesian (f : T ⟶ S) :
    (Over.map f).op ⋙ (actualStableMarkedIsomorphismFppfSheaf F G).obj ≅
      (actualStableMarkedIsomorphismFppfSheaf
        (cartesianStableFamily F f) (cartesianStableFamily G f)).obj :=
  (stableMarkedFamilyPseudofunctor g n).overMapCompPresheafHomIso (M := F) (N := G) f

section MapFormula

variable {U : Scheme.{0}}

/-- Restriction of an actual marked isomorphism reads the genuine iterated Cartesian pullback
and its original comparison isomorphisms. -/
theorem actualStableMarkedIsomorphismZariskiSheaf_map_comp
    (f : T ⟶ S) (u : U ⟶ T)
    (a : cartesianStableFamily F f ⟶ cartesianStableFamily G f) :
    (actualStableMarkedIsomorphismZariskiSheaf F G).obj.map
        (Over.homMk u : Over.mk (u ≫ f) ⟶ Over.mk f).op a =
      (cartesianStableFamilyComposition f u).inv.app F ≫
        (cartesianStableFamilyFunctor u).map a ≫
          (cartesianStableFamilyComposition f u).hom.app G := by
  let P := stableMarkedFamilyPseudofunctor g n
  change Pseudofunctor.LocallyDiscreteOpToCat.pullHom
    (F := P) a u (u ≫ f) (u ≫ f) = _
  have c := P.mapComp'_eq_mapComp f.op.toLoc u.op.toLoc
  have cF := congrArg (fun i => i.hom.toNatTrans.app F) c
  have cG := congrArg (fun i => i.inv.toNatTrans.app G) c
  exact congrArg₂ (fun b d => b ≫ (cartesianStableFamilyFunctor u).map a ≫ d) cF cG

/-- The same restriction formula along an original commuting base diagram. -/
theorem actualStableMarkedIsomorphismZariskiSheaf_map_over
    (f : T ⟶ S) (u : U ⟶ T) (w : U ⟶ S) (hw : u ≫ f = w)
    (a : cartesianStableFamily F f ⟶ cartesianStableFamily G f) :
    (actualStableMarkedIsomorphismZariskiSheaf F G).obj.map
        (Over.homMk u hw : Over.mk w ⟶ Over.mk f).op a =
      eqToHom (congrArg (cartesianStableFamily F) hw).symm ≫
        (cartesianStableFamilyComposition f u).inv.app F ≫
          (cartesianStableFamilyFunctor u).map a ≫
            (cartesianStableFamilyComposition f u).hom.app G ≫
              eqToHom (congrArg (cartesianStableFamily G) hw) := by
  subst w
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
    actualStableMarkedIsomorphismZariskiSheaf_map_comp F G f u a

end MapFormula

end WP.AlgebraicGeometry.MarkedCurves
