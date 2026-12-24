import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineMapDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualProperConnectedGroundConstants

/-! On an original trivial normalized line, an actual branch attachment
detects the constant coefficient of its original module maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.Geometry.GroundSections TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem unitCoefficient_injective {X : Scheme.{0}} :
    Function.Injective (unitCoefficient (C := X)) := by
  intro a b h
  ext U r
  rw [unitMapValue, unitMapValue, h]

/-- For two actual modules trivialized on the same component, a
pullback detecting global functions also detects their whole module map. -/
theorem actualTrivialLineHom_pullback_injective {X Y : Scheme.{0}} {M N : X.Modules}
    (x : Y ⟶ X) (hx : Function.Injective x.appTop) (i : M ≅ unit X) (j : N ≅ unit X) :
    Function.Injective (fun a : M ⟶ N => (Scheme.Modules.pullback x).map a) := by
  intro a b h
  let P := Scheme.Modules.pullback x
  let u := i.inv ≫ a ≫ j.hom
  let v := i.inv ≫ b ≫ j.hom
  have h' : P.map a = P.map b := h
  have hP : P.map u = P.map v := by
    simp only [u, v, Functor.map_comp, h']
  have hU := congrArg (fun c => unitCoefficient ((unitPullbackIso x).inv ≫ c ≫
    (unitPullbackIso x).hom)) hP
  rw [unitCoefficient_pullback, unitCoefficient_pullback] at hU
  have huv : u = v := unitCoefficient_injective (hx hU)
  apply (cancel_epi i.inv).mp
  apply (cancel_mono j.hom).mp
  simpa only [u, v, Category.assoc] using huv

private theorem rationalPoint_appTop_injective {K : Type} [Field K] {X : Scheme.{0}}
    (r : X ⟶ Spec (CommRingCat.of K)) (x : Spec (CommRingCat.of K) ⟶ X) (hx : x ≫ r = 𝟙 _)
    (hConst : Function.Surjective (constants r)) : Function.Injective x.appTop := by
  intro a b hab
  obtain ⟨c, rfl⟩ := hConst a
  obtain ⟨d, rfl⟩ := hConst b
  have h : constants r ≫ x.appTop = (Scheme.ΓSpecIso (CommRingCat.of K)).inv := by
    rw [constants_naturality, hx, constants, Scheme.Hom.id_appTop, Category.comp_id]
  have h' : (Scheme.ΓSpecIso (CommRingCat.of K)).inv c =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv d := by
    rw [← h]
    exact hab
  have hcd := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of K)).inv).injective h'
  exact congrArg (constants r) hcd

set_option maxHeartbeats 2200000 in
-- The actual composite rational point is literally the same from either branch.
/-- Equality on a second normalized component forces equality on the
trivial component when the two branches share an original rational node. -/
theorem actualTrivialLineHom_eq_of_attachment {K : Type} [Field K] {X B G : Scheme.{0}}
    {M N : X.Modules} (f : B ⟶ X) (g : G ⟶ X)
    (r : B ⟶ Spec (CommRingCat.of K)) (x : Spec (CommRingCat.of K) ⟶ B)
    (y : Spec (CommRingCat.of K) ⟶ G) (hx : x ≫ r = 𝟙 _) (hxy : x ≫ f = y ≫ g)
    (hConst : Function.Surjective (constants r))
    (i : (Scheme.Modules.pullback f).obj M ≅ unit B)
    (j : (Scheme.Modules.pullback f).obj N ≅ unit B) {a b : M ⟶ N}
    (hGood : (Scheme.Modules.pullback g).map a = (Scheme.Modules.pullback g).map b) :
    (Scheme.Modules.pullback f).map a = (Scheme.Modules.pullback f).map b := by
  let E := Scheme.Modules.pullbackComp x f ≪≫ Scheme.Modules.pullbackCongr hxy ≪≫
    (Scheme.Modules.pullbackComp y g).symm
  apply actualTrivialLineHom_pullback_injective x (rationalPoint_appTop_injective r x hx hConst) i j
  apply (cancel_mono (E.hom.app N)).mp
  change ((Scheme.Modules.pullback f) ⋙ (Scheme.Modules.pullback x)).map a ≫ E.hom.app N =
    ((Scheme.Modules.pullback f) ⋙ (Scheme.Modules.pullback x)).map b ≫ E.hom.app N
  rw [E.hom.naturality, E.hom.naturality]
  exact congrArg (fun c => E.hom.app M ≫ (Scheme.Modules.pullback y).map c) hGood

section Normalize

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (k : Fin (n + 1))

private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev ν (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j)

/-- Any original framed Hom vanishing on the other normalized components
vanishes on the whole curve if its remaining source and target lines are
trivial and that component has an actual rational attachment to another. -/
theorem actualNormalizedLineHom_subsingleton_of_oneTrivialComponent
    (M P : X.Modules) {ι : Type} (O : ι → X.Opens) (hO : iSup O = ⊤)
    (A : ∀ i, unit (O i).toScheme ≅ (Scheme.Modules.pullback (O i).ι).obj M)
    (B : ∀ i, unit (O i).toScheme ≅ (Scheme.Modules.pullback (O i).ι).obj P)
    (hGood : ∀ j, j ≠ k → Subsingleton ((Scheme.Modules.pullback (ν e j)).obj M ⟶
      (Scheme.Modules.pullback (ν e j)).obj P))
    (eM : (Scheme.Modules.pullback (ν e k)).obj M ≅ unit (N e k))
    (eP : (Scheme.Modules.pullback (ν e k)).obj P ≅ unit (N e k))
    (hConst : Function.Surjective (constants (ν e k ≫ q)))
    (hAttach : ∃ (j : Fin (n + 1)) (_ : j ≠ k) (x : Spec (CommRingCat.of K) ⟶ N e k)
      (y : Spec (CommRingCat.of K) ⟶ N e j), x ≫ ν e k ≫ q = 𝟙 _ ∧ x ≫ ν e k = y ≫ ν e j) :
    Subsingleton (M ⟶ P) := by
  refine ⟨fun a b => actualCurveNormalizedComponents_detect_framedMaps q e M P O hO A B
    (s := a) (t := b) ?_⟩
  intro j
  by_cases h : j = k
  · subst j
    obtain ⟨l, hl, x, y, hx, hxy⟩ := hAttach
    exact actualTrivialLineHom_eq_of_attachment (ν e k) (ν e l) (ν e k ≫ q) x y hx hxy
      hConst eM eP ((hGood l hl).elim _ _)
  · exact (hGood j h).elim _ _

end Normalize

end WP.AlgebraicGeometry.MarkedCurves
