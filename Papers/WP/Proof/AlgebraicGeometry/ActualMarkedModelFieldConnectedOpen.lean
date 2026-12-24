import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteMapGenericEmbeddedDomain
import Papers.WP.Proof.AlgebraicGeometry.ActualNestedFiniteDomainConnectedOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeLineMarkedConnectedOpen

/-! Original proper flat marked models with a prestable geometric generic
fibre have connected field fibres over an actual generic base open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.RelativeP1 WP.Geometry.Prestable
open WP.Geometry.GroundSections
open scoped WP.Geometry.RelativeP1 nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev scalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

private theorem linePoint_evalZero {B : Type} [CommRing B]
    (z : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of ℂ)) :
    basePoint ℂ B ((Spec.preimage z).hom.comp (Polynomial.evalRingHom (0 : ℂ))) = z := by
  have h : basePoint ℂ B ((Spec.preimage z).hom.comp (Polynomial.evalRingHom (0 : ℂ))) =
      Spec.map (Spec.preimage z) := by
    rw [basePoint]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change (Spec.preimage z).hom ((Polynomial.C r).eval 0) = (Spec.preimage z).hom r
    rw [Polynomial.eval_C]
  exact h.trans (Spec.map_preimage z)

set_option maxHeartbeats 2100000 in
-- Carry the actual marking, original generic field, and the literal finite projection on one stage.
/-- An original proper flat marked model with a prestable geometric generic
fibre has connected actual field fibres on a genuine generic base open. -/
theorem exists_actualProperFlatMarkedGeneric_connectedOpen
    (A K L : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsAlgClosed L] [Algebra.IsAlgebraic K L] {X : Scheme.{0}} {g : ℕ}
    (b : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ))
    (p : X ⟶ Spec (CommRingCat.of A)) [IsProper p] [Flat p]
    (m : Spec (CommRingCat.of A) ⟶ X) (hm : m ≫ p = 𝟙 _)
    (F : PrestableFieldFibre (pullback.fst (scalar A L) p) g) :
    ∃ W : (Spec (CommRingCat.of A)).Opens, (⊥ : PrimeSpectrum A) ∈ W ∧
      ∀ (E : Type) [Field E] (y : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of A)),
        y (IsLocalRing.closedPoint E) ∈ W → ConnectedSpace ↥(pullback p y) := by
  let r := pullback.snd (lineStructureMorphism ℂ) b
  obtain ⟨M, B, d, hB, hd, f, hFin, hf⟩ :=
    exists_actualPrestableGenericFibre_finiteRelativeLine_embeddedDomain A K L b p F
  let : Algebra A M := Algebra.compHom M (algebraMap A K)
  let : Module.Finite A B := hB
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let T := Localization.Away d
  let : Algebra B T := inferInstanceAs (Algebra B (Localization.Away d))
  let : Algebra A T := Algebra.compHom T (algebraMap A B)
  let : IsDomain T := IsLocalization.Away.isDomain _ hd
  let : IsNoetherianRing T := IsLocalization.isNoetherianRing (Submonoid.powers d) T inferInstance
  let ν : B →+* L := M.val.toRingHom.comp B.val.toRingHom
  have hν : Function.Injective ν := Subtype.val_injective.comp Subtype.val_injective
  have hνA (a : A) : ν (algebraMap A B a) = algebraMap A L a := by
    rw [IsScalarTower.algebraMap_apply A K L]
    rfl
  have hAB : Function.Injective (algebraMap A B) := fun x y h =>
    (IsFractionRing.injective A K) ((algebraMap K L).injective (by
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← hνA, ← hνA, h]))
  have huD : IsUnit (ν d) := isUnit_iff_ne_zero.mpr fun h => hd (hν (h.trans (map_zero _).symm))
  let vL : T →+* L := IsLocalization.Away.lift d huD
  let : Algebra T L := vL.toAlgebra
  have hvL (x : B) : vL (algebraMap B T x) = ν x := IsLocalization.Away.lift_eq d huD x
  have hTL : Function.Injective (algebraMap T L) := by
    refine (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d) vL).mpr ?_
    intro x y
    rw [hvL, hvL]
    exact (IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors hd)).eq_iff.trans
      hν.eq_iff.symm
  let u := scalar A T
  let uB := scalar A B
  let s := scalar B T
  have hs : s ≫ uB = u := by
    change Spec.map (CommRingCat.ofHom (algebraMap B T)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A B)) = Spec.map (CommRingCat.ofHom (algebraMap A T))
    rw [← Spec.map_comp]
    rfl
  let X' := pullback u p
  let q := pullback.fst u p
  let : Flat q := inferInstanceAs (Flat (pullback.fst u p))
  let m' : Spec (CommRingCat.of T) ⟶ X' :=
    pullback.lift (𝟙 _) (u ≫ m) (by simp [Category.assoc, hm])
  have hm' : m' ≫ q = 𝟙 _ := pullback.lift_fst _ _ _
  let b' := u ≫ b
  let ρ := (Spec.preimage b').hom.comp (Polynomial.evalRingHom (0 : ℂ))
  have hb : basePoint ℂ T ρ = b' := linePoint_evalZero b'
  have H : IsPullback (pullback.snd u r ≫ pullback.fst (lineStructureMorphism ℂ) b)
      (pullback.fst u r) (lineStructureMorphism ℂ) (basePoint ℂ T ρ) := by
    rw [hb]
    exact (IsPullback.of_hasPullback u r).flip.paste_horiz
      (IsPullback.of_hasPullback (lineStructureMorphism ℂ) b)
  let E₁ := H.isoPullback
  let fT : X' ⟶ Line ℂ T ρ := f ≫ E₁.hom
  let : IsFinite f := hFin
  let : IsFinite fT := inferInstanceAs (IsFinite (f ≫ E₁.hom))
  have hfT : fT ≫ toBase ℂ T ρ = q := by
    change (f ≫ E₁.hom) ≫ pullback.snd (lineStructureMorphism ℂ) (basePoint ℂ T ρ) = _
    rw [Category.assoc, H.isoPullback_hom_snd]
    exact hf
  let : Flat (fT ≫ toBase ℂ T ρ) := hfT ▸ ‹Flat q›
  let l := scalar T L
  have hl : l ≫ u = scalar A L := by
    change Spec.map (CommRingCat.ofHom vL) ≫ Spec.map (CommRingCat.ofHom (algebraMap A T)) =
      Spec.map (CommRingCat.ofHom (algebraMap A L))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change vL (algebraMap B T (algebraMap A B x)) = algebraMap A L x
    rw [hvL, hνA]
  have P₂ : IsPullback (pullback.fst l q) (pullback.snd l q ≫ pullback.snd u p)
      (scalar A L) p := by
    rw [← hl]
    exact (IsPullback.of_hasPullback l q).paste_vert (IsPullback.of_hasPullback u p)
  let E₂ := (pullbackSymmetry q l) ≪≫ P₂.isoPullback
  have hE₂ : E₂.hom ≫ pullback.fst (scalar A L) p = pullback.snd q l := by
    simp only [E₂, Iso.trans_hom, Category.assoc, P₂.isoPullback_hom_fst,
      pullbackSymmetry_hom_comp_fst]
  have hC : Function.Surjective (constants (pullback.snd q l)) := by
    have he : constants (pullback.fst (scalar A L) p) ≫ E₂.hom.appTop =
        constants (pullback.snd q l) := by
      rw [constants, Category.assoc, ← Scheme.Hom.comp_appTop, hE₂]
      rfl
    rw [← he]
    exact (ConcreteCategory.bijective_of_isIso E₂.hom.appTop).surjective.comp F.constants.surjective
  have hMark : m' ≫ fT ≫ toBase ℂ T ρ = 𝟙 _ := by rw [hfT, hm']
  obtain ⟨a, ha, hConn⟩ :=
    exists_actualFiniteRelativeLineMarked_connectedOpen fT m' hMark hTL (hfT.symm ▸ hC)
  apply exists_actualConnectedFieldFibres_over_nestedFiniteDomainOpen hAB p d hd a ha
  intro N _ z
  let V := Localization.Away a
  let : Algebra V N := (Spec.preimage z).hom.toAlgebra
  have hz : scalar V N = z := Spec.map_preimage z
  let w := z ≫ scalar T V
  have hZ := (hConn N).1
  change ConnectedSpace ↥(pullback (fT ≫ toBase ℂ T ρ) (scalar V N ≫ scalar T V)) at hZ
  rw [hfT, hz] at hZ
  let P := (IsPullback.of_hasPullback q w).paste_horiz (IsPullback.of_hasPullback u p).flip
  change ConnectedSpace ↥(pullback p (z ≫ scalar T V ≫ s ≫ uB))
  have hw : z ≫ scalar T V ≫ s ≫ uB = w ≫ u := by
    change z ≫ scalar T V ≫ (s ≫ uB) = (z ≫ scalar T V) ≫ u
    rw [hs, Category.assoc]
  rw [hw]
  exact P.isoPullback.hom.homeomorph.connectedSpace_iff.mp hZ

end WP.AlgebraicGeometry.MarkedCurves
