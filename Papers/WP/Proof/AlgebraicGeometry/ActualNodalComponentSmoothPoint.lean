import Papers.WP.Proof.AlgebraicGeometry.ActualClosedRestOfCurveComponent
import Papers.WP.Proof.AlgebraicGeometry.ActualCurveDimensionCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualNodeGroundFieldBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothLineMarkedIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalModuleFrameScalarChange
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Genuine smooth points and principal affine point neighbourhoods on
the original reduced components of an actual nodal curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial
open WP.Geometry WP.Geometry.Prestable WP.Geometry.ComponentStability Scheme.IdealSheafData
open WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem nodeOrigin_has_strictGeneralization (K : Type) [Field K] :
    ∃ x : NodeModel K, x ⤳ nodeOrigin K ∧ x ≠ nodeOrigin K := by
  let a := NodeIntersection.affineLeft K
  let x : PrimeSpectrum (Polynomial K) := ⟨⊥, inferInstance⟩
  let o := NodeIntersection.originMorphism K (IsLocalRing.closedPoint K)
  have hxo : x ⤳ o := (PrimeSpectrum.le_iff_specializes x o).mp bot_le
  have ho : a o = nodeOrigin K := by
    change (NodeIntersection.originMorphism K ≫ a) (IsLocalRing.closedPoint K) = nodeOrigin K
    rw [NodeIntersection.origin_to_node]
    exact nodeOriginSection_closedPoint K
  refine ⟨a x, ho ▸ hxo.map a.continuous, ?_⟩
  intro h
  have hm : NodeAlgebra.xClass K ∈ (nodeOrigin K).asIdeal := by
    change NodeAlgebra.xClass K ∈ RingHom.ker (NodeAlgebra.nodeResidue K).toRingHom
    rw [RingHom.mem_ker]
    exact NodeAlgebra.nodeResidue_xClass K
  rw [← h] at hm
  change NodeAlgebra.leftBranch K (NodeAlgebra.xClass K) ∈ (⊥ : Ideal (Polynomial K)) at hm
  rw [NodeAlgebra.leftBranch_xClass, Ideal.mem_bot] at hm
  exact Polynomial.X_ne_zero hm

private theorem etale_specialization_injective {X Y : Scheme.{0}} (j : X ⟶ Y) [Etale j]
    {x y : X} (h : x ⤳ y) (he : j x = j y) : x = y := by
  let p := j.fiberToSpecResidueField (j y)
  let : Etale p := MorphismProperty.pullback_snd j (Y.fromSpecResidueField (j y)) inferInstance
  let : DiscreteTopology (j.fiber (j y)) := WP.AlgebraicGeometry.actualEtaleOverField_discrete p
  have hDis : _root_.IsDiscrete (j ⁻¹' ({j y} : Set Y)) := by
    rw [← Scheme.Hom.range_fiberι]
    simpa only [Set.image_univ] using
      (isDiscrete_univ_iff.mpr inferInstance).image (j.fiberι (j y)).isEmbedding.toIsInducing
  exact hDis.eq_of_specializes h he rfl

/-- A generic point of any original irreducible component of a nodal
field curve lies in its original relative-dimension-one smooth locus. -/
theorem actualNodal_componentGenericPoint_smoothAt {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (hNodal : AtWorstNodal q)
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X) {x : X} (hx : IsGenericPoint x Z) :
    SmoothAt q x := by
  rcases hNodal x with hs | hNode
  · exact hs
  · obtain ⟨c⟩ := hNode
    exfalso
    let : Etale c.toCurve := c.curveEtale
    let : Etale c.toNode := c.nodeEtale
    obtain ⟨y, hy, hne⟩ := nodeOrigin_has_strictGeneralization K
    obtain ⟨z, hz, hzy⟩ := Flat.generalizingMap c.toNode (c.origin_point.symm ▸ hy)
    have hzy' : c.toCurve z ⤳ x :=
      (congrArg (fun w : X => c.toCurve z ⤳ w) c.curve_point).mp (hz.map c.toCurve.continuous)
    have hs : Z ⊆ closure ({c.toCurve z} : Set X) :=
      (hx.mem_closed_set_iff isClosed_closure).mp (specializes_iff_mem_closure.mp hzy')
    have hs' : closure ({c.toCurve z} : Set X) ⊆ Z :=
      hZ.2 (isGenericPoint_closure (x := c.toCurve z)).isIrreducible hs
    have hGen : IsGenericPoint (c.toCurve z) Z :=
      (hs.antisymm hs').symm ▸ isGenericPoint_closure
    have he : c.toCurve z = c.toCurve c.point := (hGen.eq hx).trans c.curve_point.symm
    have hEq := congrArg c.toNode (etale_specialization_injective c.toCurve hz he)
    exact hne (hzy.symm.trans (hEq.trans c.origin_point))

set_option maxHeartbeats 1400000 in
-- Choose a genuine affine principal presentation before transporting it to the component.
/-- A nonempty original open smooth of relative dimension one contains a
ground-rational point with principal defining ideal on an original affine chart. -/
theorem actualSmoothOpen_exists_principalRationalPoint
    {K : Type} [Field K] [IsAlgClosed K] {A Q : Scheme.{0}}
    (p : A ⟶ Spec (CommRingCat.of K)) (j : Q ⟶ A) [IsOpenImmersion j] [Nonempty Q]
    [SmoothOfRelativeDimension 1 (j ≫ p)] :
    ∃ (U : A.Opens) (_ : IsAffineOpen U) (a : Spec (CommRingCat.of K) ⟶ U.toScheme) (t : Γ(A, U)),
      a ≫ U.ι ≫ p = 𝟙 _ ∧ t ≠ 0 ∧
        RingHom.ker (U.topIso.inv ≫ a.appTop).hom = Ideal.span {t} := by
  let q := j ≫ p
  let x : Q := Classical.choice inferInstance
  let : SmoothOfRelativeDimension 1 q := inferInstanceAs (SmoothOfRelativeDimension 1 (j ≫ p))
  obtain ⟨V, _, O, hO, hx, hVO, hStd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := q) x
  have hTop : V = ⊤ := top_unique fun z _ => Subsingleton.elim (q x) z ▸ hVO hx
  subst V
  let R : CommRingCat := Γ(Q, O)
  let c := WP.AlgebraicGeometry.CurveGenus.affineGroundConstants q O
  let : Algebra K R := c.hom.toAlgebra
  have hc : Spec.preimage (hO.fromSpec ≫ q) = c :=
    specPreimage_affineGroundConstants (p := q) hO
  have hOver : Spec.map (CommRingCat.ofHom (algebraMap K R)) = hO.fromSpec ≫ q := by
    change Spec.map c = _
    rw [← hc, Spec.map_preimage]
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 K R := by
    apply (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).mp
    change c.hom.IsStandardSmoothOfRelativeDimension 1
    have h' := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)).right
      (q.appLE ⊤ O hVO).hom (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv hStd
    exact h'
  let r := Spec.map (CommRingCat.ofHom (algebraMap K R))
  let : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  let : LocallyOfFiniteType r := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K R)))
    rw [hOver]
    infer_instance
  let : JacobsonSpace (Spec R) := LocallyOfFiniteType.jacobsonSpace r
  let : Nonempty (Spec R) := ⟨hO.isoSpec.hom ⟨x, hx⟩⟩
  obtain ⟨z, -, hz⟩ := nonempty_inter_closedPoints Set.univ_nonempty
    (isClosed_univ : IsClosed (Set.univ : Set (Spec R))).isLocallyClosed
  let b := pointOfClosedPoint r z hz
  let b₀ := Spec.preimage b
  have hb : CommRingCat.ofHom (algebraMap K R) ≫ b₀ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
    exact pointOfClosedPoint_comp r z hz
  let ε : R →ₐ[K] K :=
    { __ := b₀.hom
      commutes' := fun k => ConcreteCategory.congr_hom hb k }
  obtain ⟨d, _, ε', -, g, hg, hReg⟩ :=
    actualStandardSmoothLineMarkedIdeal_regularPrincipal_over_any_base ε
  let T := Localization.Away d
  let l := Spec.map (CommRingCat.ofHom (algebraMap R T))
  let : IsOpenImmersion l := IsOpenImmersion.of_isLocalization d
  let u := l ≫ hO.fromSpec ≫ j
  let U := u.opensRange
  let e := u.isoOpensRange
  let s := Spec.map (CommRingCat.ofHom ε'.toRingHom)
  let a := s ≫ e.hom
  let isoΓ : Γ(A, U) ≅ CommRingCat.of T :=
    U.topIso.symm ≪≫ (Scheme.Γ.mapIso e.op) ≪≫ Scheme.ΓSpecIso (CommRingCat.of T)
  let t := isoΓ.inv g
  refine ⟨U, isAffineOpen_opensRange u, a, t, ?_, ?_, ?_⟩
  · change (s ≫ e.hom) ≫ U.ι ≫ p = 𝟙 _
    rw [Category.assoc, ← Category.assoc e.hom, Scheme.Hom.isoOpensRange_hom_ι]
    change s ≫ (l ≫ hO.fromSpec ≫ j) ≫ p = 𝟙 _
    rw [Category.assoc l, Category.assoc hO.fromSpec, ← hOver, ← Spec.map_comp, ← Spec.map_comp]
    rw [← Spec.map_id]
    congr 1
    ext k
    change ε' (algebraMap R T (algebraMap K R k)) = k
    rw [← IsScalarTower.algebraMap_apply K R T, ε'.commutes]
    rfl
  · intro ht
    have h' : g = 0 := isoΓ.commRingCatIsoToRingEquiv.symm.injective (ht.trans (map_zero _).symm)
    let : Nontrivial T := (ε'.toRingHom.domain_nontrivial)
    exact (show (0 : T) ∉ nonZeroDivisorsRight T from zero_notMem_nonZeroDivisorsRight) (h' ▸ hReg)
  · have hComp : ((U.topIso.inv ≫ a.appTop) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom =
        ε'.toRingHom.comp isoΓ.hom.hom := by
      change CommRingCat.Hom.hom ((U.topIso.inv ≫ (s ≫ e.hom).appTop) ≫
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom) = _
      rw [Scheme.Hom.comp_appTop, Category.assoc, Category.assoc, Scheme.ΓSpecIso_naturality]
      rfl
    have hKer : RingHom.ker (U.topIso.inv ≫ a.appTop).hom =
        RingHom.ker ((U.topIso.inv ≫ a.appTop) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom := by
      ext z
      simp only [RingHom.mem_ker, CommRingCat.hom_comp, RingHom.comp_apply]
      exact (map_eq_zero_iff _
        (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective).symm
    rw [hKer, hComp, ← RingHom.comap_ker, hg]
    have hSpan : Ideal.span {g} = (Ideal.span {t}).map isoΓ.hom.hom := by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun x : T => Ideal.span ({x} : Set T))
        (isoΓ.commRingCatIsoToRingEquiv.apply_symm_apply g).symm
    rw [hSpan]
    exact Ideal.comap_map_of_bijective _ isoΓ.commRingCatIsoToRingEquiv.bijective

set_option maxHeartbeats 1400000 in
-- The exclusive open of the original component is identified scheme-theoretically.
/-- Each original reduced closed component of an actual nodal field
curve over an algebraically closed ground admits a genuine rational
point with a regular principal affine neighbourhood. -/
theorem actualNodal_closedComponent_exists_principalRationalPoint
    {K : Type} [Field K] [IsAlgClosed K] {X A : Scheme.{0}} [IsNoetherian X] [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) (hNodal : AtWorstNodal q)
    (i : A ⟶ X) [IsClosedImmersion i] (hI : Set.range i ∈ irreducibleComponents X) :
    ∃ (U : A.Opens) (_ : IsAffineOpen U) (a : Spec (CommRingCat.of K) ⟶ U.toScheme) (t : Γ(A, U)),
      a ≫ U.ι ≫ i ≫ q = 𝟙 _ ∧ t ≠ 0 ∧
        RingHom.ker (U.topIso.inv ≫ a.appTop).hom = Ideal.span {t} := by
  let Z := Set.range i
  let x := hI.1.genericPoint
  have hx : IsGenericPoint x Z :=
    hI.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hI)
  let V : X.Opens := ⟨(otherComponentSet Z)ᶜ, (otherComponentsClosed Z).isClosed'.isOpen_compl⟩
  have hxV : x ∈ V := by
    change x ∉ otherComponentSet Z
    rintro ⟨W, hW, hne, hxW⟩
    have hZW := (hx.mem_closed_set_iff (isClosed_of_mem_irreducibleComponents W hW)).mp hxW
    exact hne ((hI.2 hW.1 hZW).antisymm hZW)
  have hVZ : (V : Set X) ⊆ Z := by
    intro v hv
    have hv' : v ∈ ⋃₀ irreducibleComponents X := by
      rw [sUnion_irreducibleComponents]
      trivial
    obtain ⟨W, hW, hvW⟩ := hv'
    by_contra hn
    exact hv ⟨W, hW, fun he => hn (he ▸ hvW), hvW⟩
  let B := i ⁻¹ᵁ V
  let d := i ∣_ V
  let : IsClosedImmersion d := inferInstanceAs (IsClosedImmersion (i ∣_ V))
  let : Surjective d := ⟨fun v => by
    obtain ⟨a, ha⟩ := hVZ v.property
    have haV : a ∈ B := by change i a ∈ V; rw [ha]; exact v.property
    refine ⟨⟨a, haV⟩, Subtype.ext ?_⟩
    exact (morphismRestrict_base_coe i V ⟨a, haV⟩).trans ha⟩
  let : IsIso d := isIso_of_isClosedImmersion_of_surjective d
  let e := asIso d
  obtain ⟨P, k, hk, y, hy, hs⟩ := actualNodal_componentGenericPoint_smoothAt q hNodal hI hx
  let : IsOpenImmersion k := hk
  let W := k ⁻¹ᵁ V
  let u := k ∣_ V
  let : IsOpenImmersion u := inferInstanceAs (IsOpenImmersion (k ∣_ V))
  let j : W.toScheme ⟶ A := u ≫ e.inv ≫ B.ι
  let : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (u ≫ e.inv ≫ B.ι))
  let : Nonempty W.toScheme := ⟨⟨y, by change k y ∈ V; rw [hy]; exact hxV⟩⟩
  have hj : j ≫ i = W.ι ≫ k := by
    change (u ≫ e.inv ≫ B.ι) ≫ i = _
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι i V]
    change u ≫ e.inv ≫ e.hom ≫ V.ι = _
    rw [Iso.inv_hom_id_assoc]
    exact morphismRestrict_ι k V
  let : SmoothOfRelativeDimension 1 (j ≫ i ≫ q) := by
    rw [← Category.assoc j, hj, Category.assoc]
    exact HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension 1)
      W.ι (k ≫ q) hs
  exact actualSmoothOpen_exists_principalRationalPoint (i ≫ q) j

/-- The principal basic open of the original point equation is exactly
the complement of the original rational point inside the affine chart. -/
theorem actualPrincipalRationalPoint_basicOpen_eq_compl_range
    {K : Type} [Field K] {A : Scheme.{0}} (p : A ⟶ Spec (CommRingCat.of K))
    {U : A.Opens} (hU : IsAffineOpen U) (a : Spec (CommRingCat.of K) ⟶ U.toScheme)
    (ha : a ≫ U.ι ≫ p = 𝟙 _) (t : Γ(A, U))
    (ht : RingHom.ker (U.topIso.inv ≫ a.appTop).hom = Ideal.span {t}) :
    (A.basicOpen t : Set A) = (U : Set A) \ Set.range (a ≫ U.ι) := by
  let : IsClosedImmersion a := isClosedImmersion_of_comp_eq_id (U.ι ≫ p) a ha
  let : IsAffine U.toScheme := hU
  let v := U.topIso.inv t
  let f := U.topIso.inv.hom
  have hf : Function.Surjective f := U.topIso.commRingCatIsoToRingEquiv.symm.surjective
  have hKer : RingHom.ker a.appTop.hom = Ideal.span {v} := by
    rw [CommRingCat.hom_comp, ← RingHom.comap_ker] at ht
    have h := congrArg (Ideal.map f) ht
    rw [Ideal.map_comap_of_surjective _ hf, Ideal.map_span, Set.image_singleton] at h
    exact h
  let T : U.toScheme.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hRange : Set.range a = (↑(U.toScheme.basicOpen v) : Set U.toScheme)ᶜ := by
    rw [← a.isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker]
    ext y
    change y ∈ a.ker.support ↔ y ∈ (↑(U.toScheme.basicOpen v) : Set U.toScheme)ᶜ
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (I := a.ker) (U := T) (Opens.mem_top y),
      a.ker_apply T]
    change y ∈ U.toScheme.zeroLocus
      (RingHom.ker a.appTop.hom : Set Γ(U.toScheme, ⊤)) ↔ _
    rw [hKer, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
  rw [← U.ι_image_basicOpen_topIso_inv]
  ext x
  change x ∈ U.ι '' (↑(U.toScheme.basicOpen v) : Set U.toScheme) ↔
    x ∈ (U : Set A) \ Set.range (a ≫ U.ι)
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.property, ?_⟩
    rintro ⟨z, hz⟩
    have hEq : a z = y := U.ι.isOpenEmbedding.injective hz
    apply (show y ∉ Set.range a from fun h => (hRange ▸ h) hy)
    exact ⟨z, hEq⟩
  · rintro ⟨hx, hr⟩
    let y : U.toScheme := ⟨x, hx⟩
    refine ⟨y, ?_, rfl⟩
    by_contra hy
    have ha' : y ∈ Set.range a := hRange.symm ▸ hy
    obtain ⟨z, hz⟩ := ha'
    exact hr ⟨z, congrArg U.ι hz⟩

end WP.AlgebraicGeometry.MarkedCurves
