import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroComponentRigidity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedFinitePresentation

/-! Arbitrary stable genus-zero fibres and the diagonal of the original marked stack. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {n : ℕ} {K : Type} [Field K] [IsAlgClosed K] {X S : Scheme.{0}}

/-- A marked automorphism of an actual stable rational field fibre is the identity,
with no assumption on the number or arrangement of components. -/
theorem actualStableRationalTree_rigidity [IsReduced X] [ConnectedSpace ↥X]
    {q : X ⟶ Spec (CommRingCat.of K)} (h : PrestableFieldFibre q 0)
    {s : Fin n → (Spec (CommRingCat.of K) ⟶ X)} (hs : ∀ i, s i ≫ q = 𝟙 _)
    [Finite (MarkedFamilyIso q q s s)] (e : MarkedFamilyIso q q s s) :
    e.iso.hom = 𝟙 _ := by
  have hp := h.proper
  have ht := actualField_rationalComponentStable_of_closedLineComponents q h s hs
    (actualGenusZero_closedComponent_exists_line q h)
  let i := equalizer.ι e.iso.hom (𝟙 _)
  let : Surjective i := ⟨by
    intro x
    have hx : x ∈ ⋃₀ irreducibleComponents ↥X := by
      rw [sUnion_irreducibleComponents]
      exact Set.mem_univ _
    obtain ⟨Z, hZ, hz⟩ := hx
    obtain ⟨j, hr, he⟩ := RationalTree.component_fix h ht hs e ⟨Z, hZ⟩
    change Set.range j = Z at hr
    obtain ⟨z, rfl⟩ := hr.symm ▸ hz
    let a := equalizer.lift j (he.trans (Category.comp_id _).symm)
    refine ⟨a z, ?_⟩
    change (a ≫ i) z = _
    rw [show a ≫ i = j from equalizer.lift_ι _ _]⟩
  exact ext_of_isDominant_of_isSeparated q (e.hom_over.trans (Category.id_comp _).symm)
    i (equalizer.condition _ _)

variable (F G : StableMarkedCurveFamily S 0 n)

/-- At all geometric points the set of actual marked isomorphisms has at most one element. -/
theorem actualStableGenusZero_geometric_subsingleton (y : Spec (CommRingCat.of K) ⟶ S) :
    Subsingleton (cartesianStableFamily F y ⟶ cartesianStableFamily G y) := by
  let p := F.prestable.projection
  let : GeometricallyConnected p := F.prestable.connected
  let : GeometricallyReduced p := F.prestable.reduced
  let : ConnectedSpace ↥(pullback p y) :=
    GeometricallyConnected.geometrically_connectedSpace y _ _ (IsPullback.of_hasPullback _ _)
  let : IsReduced (pullback p y) :=
    GeometricallyReduced.geometrically_isReduced y _ _ (IsPullback.of_hasPullback _ _)
  let h := F.prestable.geometricFibres K y
  let s := fibreMarks F.prestable y
  let : Finite (MarkedFamilyIso (pullback.snd p y) (pullback.snd p y) s s) := F.stable K y
  have hs (i : Fin n) : s i ≫ pullback.snd p y = 𝟙 _ :=
    cartesianMarks_snd p y _ F.prestable.section_eq i
  refine ⟨fun a b => ?_⟩
  have he : a ≫ inv b = 𝟙 _ := by
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    exact actualStableRationalTree_rigidity h hs (a ≫ inv b)
  exact (cancel_mono (inv b)).mp (he.trans (IsIso.hom_inv_id b).symm)

omit [Field K] [IsAlgClosed K] in
private theorem mono_of_unique_geometric (p : X ⟶ S)
    [FormallyUnramified p] [LocallyOfFiniteType p]
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (a b : Spec (CommRingCat.of L) ⟶ X),
      a ≫ p = b ≫ p → a = b) : Mono p := by
  let Y := pullback p p
  let d := pullback.diagonal p
  have : IsOpenImmersion d := FormallyUnramified.isOpenImmersion_diagonal p
  have hs : Function.Surjective d := by
    intro x
    let k := Y.residueField x
    let L := AlgebraicClosure k
    let t := Spec.algebraMap k L ≫ Y.fromSpecResidueField x
    let a := t ≫ pullback.fst p p
    let b := t ≫ pullback.snd p p
    have he : a = b := h L a b (by unfold a b; rw [Category.assoc t,
      pullback.condition, Category.assoc t])
    have hd : a ≫ d = t := by
      apply pullback.hom_ext
      · rw [Category.assoc, show d ≫ pullback.fst p p = 𝟙 _ from pullback.diagonal_fst p,
          Category.comp_id]
      rw [Category.assoc, show d ≫ pullback.snd p p = 𝟙 _ from pullback.diagonal_snd p,
        Category.comp_id]
      exact he
    refine ⟨a (IsLocalRing.closedPoint L), ?_⟩
    rw [← Scheme.Hom.comp_apply, hd]
    exact Y.fromSpecResidueField_apply x _
  apply (pullback.isIso_diagonal_iff p).mp
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top d
  exact TopologicalSpace.Opens.ext (Set.range_eq_univ.mpr hs)

omit [Field K] [IsAlgClosed K] in
/-- Even on nonreduced bases the actual diagonal representative is a monomorphism. -/
theorem actualStableGenusZero_representative_mono (Y : Over S)
    (e : (actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Y)
    [FormallyUnramified Y.hom] [LocallyOfFiniteType Y.hom] : Mono Y.hom := by
  apply mono_of_unique_geometric
  intro L _ _ a b h
  let y := a ≫ Y.hom
  let u : Over.mk y ⟶ Y := Over.homMk a rfl
  let v : Over.mk y ⟶ Y := Over.homMk b h.symm
  have he : u = v := e.homEquiv.injective
    ((actualStableGenusZero_geometric_subsingleton F G y).elim _ _)
  exact congrArg Over.Hom.left he

end WP.AlgebraicGeometry.MarkedCurves
