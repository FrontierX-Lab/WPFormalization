import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentSmoothPoint

/-! The original nodal curve has a genuine principal rational point in
the exclusive open of each of its irreducible components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

set_option maxHeartbeats 750000 in
-- Move the point, its affine chart and its kernel along an actual open inclusion.
/-- The original principal equation and its rational point transfer along
the chosen open subscheme inclusion. -/
theorem actualPrincipalRationalPoint_ambientOpen
    (q : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens) (U : V.toScheme.Opens)
    (hU : IsAffineOpen U) (a : Spec (CommRingCat.of K) ⟶ U.toScheme) (t : Γ(V.toScheme, U))
    (ha : a ≫ U.ι ≫ V.ι ≫ q = 𝟙 _)
    (ht : RingHom.ker (U.topIso.inv ≫ a.appTop).hom = Ideal.span {t}) :
    ∃ (W : X.Opens) (_ : IsAffineOpen W) (b : Spec (CommRingCat.of K) ⟶ W.toScheme) (s : Γ(X, W)),
      W ≤ V ∧ b ≫ W.ι ≫ q = 𝟙 _ ∧
        RingHom.ker (W.topIso.inv ≫ b.appTop).hom = Ideal.span {s} := by
  let v := U.ι ≫ V.ι
  let W := v.opensRange
  let e := v.isoOpensRange
  let α : Γ(X, W) ≅ Γ(V.toScheme, U) :=
    W.topIso.symm ≪≫ Scheme.Γ.mapIso e.op ≪≫ U.topIso
  let b := a ≫ e.hom
  let s := α.inv t
  have hAffine : IsAffine U.toScheme := hU
  refine ⟨W,isAffineOpen_opensRange v,b,s,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (U.ι x).property
  · change (a ≫ e.hom) ≫ W.ι ≫ q = 𝟙 _
    rw [Category.assoc, ← Category.assoc e.hom, Scheme.Hom.isoOpensRange_hom_ι]
    exact ha
  · have hComp : W.topIso.inv ≫ b.appTop = α.hom ≫ U.topIso.inv ≫ a.appTop := by
      change W.topIso.inv ≫ (a ≫ e.hom).appTop = _
      rw [Scheme.Hom.comp_appTop]
      change W.topIso.inv ≫ e.hom.appTop ≫ a.appTop =
        (W.topIso.inv ≫ e.hom.appTop ≫ U.topIso.hom) ≫ U.topIso.inv ≫ a.appTop
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hComp, CommRingCat.hom_comp, ← RingHom.comap_ker, ht]
    have ht' : Ideal.span {t} = (Ideal.span {s}).map α.hom.hom := by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun z : Γ(V.toScheme, U) => Ideal.span ({z} : Set Γ(V.toScheme, U)))
        (α.commRingCatIsoToRingEquiv.apply_symm_apply t).symm
    rw [ht']
    exact Ideal.comap_map_of_bijective _ α.commRingCatIsoToRingEquiv.bijective

set_option maxHeartbeats 950000 in
-- The selected original chart lies entirely in the exclusive open of the component.
/-- The original component pole can be chosen inside the given open containing its generic point. -/
theorem actualNodal_componentAmbientPrincipalRationalPoint_in
    [IsAlgClosed K] [IsNoetherian X]
    (q : X ⟶ Spec (CommRingCat.of K)) (hNodal : AtWorstNodal q)
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X)
    (G : X.Opens) (hG : hZ.1.genericPoint ∈ G) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (a : Spec (CommRingCat.of K) ⟶ U.toScheme) (t : Γ(X, U)),
      U ≤ G ∧ (U : Set X) ⊆ Z ∧
        (∀ W ∈ irreducibleComponents X, W ≠ Z → Disjoint (U : Set X) W) ∧
        a ≫ U.ι ≫ q = 𝟙 _ ∧ RingHom.ker (U.topIso.inv ≫ a.appTop).hom = Ideal.span {t} := by
  let x := hZ.1.genericPoint
  have hx : IsGenericPoint x Z :=
    hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  obtain ⟨P,k,hk,y,hy,hs⟩ := actualNodal_componentGenericPoint_smoothAt q hNodal hZ hx
  let : IsOpenImmersion k := hk
  let E : X.Opens := ⟨(otherComponentSet Z)ᶜ, (otherComponentsClosed Z).isClosed'.isOpen_compl⟩
  let V := E ⊓ G
  have hxE : x ∈ E := by
    change x ∉ otherComponentSet Z
    rintro ⟨W,hW,hne,hxW⟩
    have hZW := (hx.mem_closed_set_iff (isClosed_of_mem_irreducibleComponents W hW)).mp hxW
    exact hne ((hZ.2 hW.1 hZW).antisymm hZW)
  have hxV : x ∈ V := ⟨hxE, hG⟩
  have hVZ : (V : Set X) ⊆ Z := by
    intro v hv
    have hv' : v ∈ ⋃₀ irreducibleComponents X := by
      rw [sUnion_irreducibleComponents]
      trivial
    obtain ⟨W,hW,hvW⟩ := hv'
    by_contra hn
    exact hv.1 ⟨W,hW,fun he => hn (he ▸ hvW),hvW⟩
  let Q := k ⁻¹ᵁ V
  let j := k ∣_ V
  let : Nonempty Q.toScheme := ⟨⟨y, by change k y ∈ V; rw [hy]; exact hxV⟩⟩
  let : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (k ∣_ V))
  let : SmoothOfRelativeDimension 1 (j ≫ (V.ι ≫ q)) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    exact HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension 1)
      Q.ι (k ≫ q) hs
  obtain ⟨U,hU,a,t,ha,_,ht⟩ :=
    actualSmoothOpen_exists_principalRationalPoint (V.ι ≫ q) j
  obtain ⟨W,hW,b,s,hWV,hb,hKer⟩ := actualPrincipalRationalPoint_ambientOpen q V U hU a t ha ht
  refine ⟨W,hW,b,s,hWV.trans inf_le_right,fun _ h => hVZ (hWV h),?_,hb,hKer⟩
  intro C hC hne
  exact Set.disjoint_left.mpr fun z hz hzC => (hWV hz).1 ⟨C,hC,hne,hzC⟩

/-- The generic point of each original component belongs to the actual smooth locus. -/
theorem actualNodal_componentGenericPoint_mem_smoothLocus
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation q] (hNodal : AtWorstNodal q)
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X) {x : X} (hx : IsGenericPoint x Z) :
    x ∈ q.smoothLocus := by
  obtain ⟨P,k,hk,y,hy,hs⟩ := actualNodal_componentGenericPoint_smoothAt q hNodal hZ hx
  let : IsOpenImmersion k := hk
  let : Smooth (k ≫ q) := by
    let := hs
    exact SmoothOfRelativeDimension.smooth 1 (k ≫ q)
  rw [← hy]
  change y ∈ k ⁻¹ᵁ q.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  trivial

/-- The principal pole on each original component can be chosen on an
actual affine neighbourhood contained in the original smooth locus. -/
theorem actualNodal_componentAmbientPrincipalRationalPoint_smooth [IsAlgClosed K] [IsNoetherian X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation q] (hNodal : AtWorstNodal q)
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (a : Spec (CommRingCat.of K) ⟶ U.toScheme) (t : Γ(X, U)),
      U ≤ q.smoothLocus ∧ (U : Set X) ⊆ Z ∧
        (∀ W ∈ irreducibleComponents X, W ≠ Z → Disjoint (U : Set X) W) ∧
        a ≫ U.ι ≫ q = 𝟙 _ ∧ RingHom.ker (U.topIso.inv ≫ a.appTop).hom = Ideal.span {t} := by
  have hx := hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  exact actualNodal_componentAmbientPrincipalRationalPoint_in q hNodal hZ q.smoothLocus
    (actualNodal_componentGenericPoint_mem_smoothLocus q hNodal hZ hx)

/-- Each irreducible component of the actual nodal curve admits a
rational principal point on the total curve that lies on that component
alone. -/
theorem actualNodal_componentAmbientPrincipalRationalPoint [IsAlgClosed K] [IsNoetherian X]
    (q : X ⟶ Spec (CommRingCat.of K)) (hNodal : AtWorstNodal q)
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (a : Spec (CommRingCat.of K) ⟶ U.toScheme) (t : Γ(X, U)),
      (U : Set X) ⊆ Z ∧
        (∀ W ∈ irreducibleComponents X, W ≠ Z → Disjoint (U : Set X) W) ∧
        a ≫ U.ι ≫ q = 𝟙 _ ∧ RingHom.ker (U.topIso.inv ≫ a.appTop).hom = Ideal.span {t} := by
  obtain ⟨U, hU, a, t, -, hZ, hDisj, hGround, hKer⟩ :=
    actualNodal_componentAmbientPrincipalRationalPoint_in q hNodal hZ ⊤ trivial
  exact ⟨U, hU, a, t, hZ, hDisj, hGround, hKer⟩

end WP.AlgebraicGeometry.MarkedCurves
