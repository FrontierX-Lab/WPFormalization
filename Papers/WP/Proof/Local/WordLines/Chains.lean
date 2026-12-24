import Papers.WP.Proof.Local.WordLines.Families
import Papers.WP.Proof.Local.FullSupportStabilizer.IndexedChains

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.WordLines
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum
open WP.V5.Local.FullSupportStabilizer WP.V5.Stage1
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut

variable (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma)) (W : Finset PSL2)
  (D : WordRootFamily Gamma W)

include D in
theorem wordLineAt_nonempty (i : axialWords W × Deck Gamma) : (wordLineAt Gamma W i).Nonempty :=
  ⟨(i.2 : PSL2) • (D i.1).root.axis 0,
    (D i.1).root.axis 0,(D i.1).axisSet_eq.symm ▸ mem_range_self 0,rfl⟩

theorem wordLineAt_deck_mul (i : axialWords W × Deck Gamma) (g : Deck Gamma) :
    wordLineAt Gamma W (i.1,g*i.2) =
      (fun z : ℍ => (g : PSL2) • z) '' wordLineAt Gamma W i := by
  simp only [wordLineAt,Subgroup.coe_mul,image_image,mul_smul]

include l D in
/-- The ACTUAL word-line path criterion, now proved on original Γ word/deck
indices, not merely on a native primitive-class index. -/
theorem word_components_eq_iff_indexedChain (i j : axialWords W × Deck Gamma)
    {x y : ℍ} (hx : x ∈ wordLineAt Gamma W i) (hy : y ∈ wordLineAt Gamma W j) :
    connectedComponentIn (wordGraph Gamma W) x = connectedComponentIn (wordGraph Gamma W) y ↔
      Relation.ReflTransGen
        (fun a b : axialWords W × Deck Gamma =>
          (wordLineAt Gamma W a ∩ wordLineAt Gamma W b).Nonempty) i j := by
  let := CoherentLift.native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  let := CoherentLift.lift_free (Deck Gamma) l
  let := CoherentLift.lift_discrete (Deck Gamma) l
  have hi : wordLineAt Gamma W i ∈ liftLines l.group (wordCatalogue Gamma l W D) :=
    (wordLine_family_eq_native Gamma l W D).subset (mem_range_self i)
  have hj : wordLineAt Gamma W j ∈ liftLines l.group (wordCatalogue Gamma l W D) :=
    (wordLine_family_eq_native Gamma l W D).subset (mem_range_self j)
  rw [←wordCatalogue_upstairs_eq Gamma l W D]
  rw [native_components_eq_iff_lineChain l.group (wordCatalogue Gamma l W D) hi hj hx hy]
  rw [←wordLine_family_eq_native Gamma l W D]
  exact indexed_lineChain_iff (wordLineAt Gamma W) (wordLineAt_nonempty Gamma W D) i j

include l D in
/-- Full SAME-core support iff finite word-axis paths reach EVERY actual
deck translate of the seed. The complete quotient may have infinite area;
only actual core interior nonemptiness is required. -/
theorem word_hull_eq_core_iff_all_indexedChains (i : axialWords W × Deck Gamma)
    {x : ℍ} (hx : x ∈ wordLineAt Gamma W i)
    (hInt : (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty) :
    WP.External.ShortSupportingPieceGeometry.closedGeodesicHull
        (connectedComponentIn (wordGraph Gamma W) x) = CoreCover.coreDomain Gamma.val.group ↔
      ∀ g : Deck Gamma, Relation.ReflTransGen
        (fun a b : axialWords W × Deck Gamma =>
          (wordLineAt Gamma W a ∩ wordLineAt Gamma W b).Nonempty) i (i.1,g*i.2) := by
  let := CoherentLift.native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  let := CoherentLift.lift_free (Deck Gamma) l
  let := CoherentLift.lift_discrete (Deck Gamma) l
  have hi : wordLineAt Gamma W i ∈ liftLines l.group (wordCatalogue Gamma l W D) :=
    (wordLine_family_eq_native Gamma l W D).subset (mem_range_self i)
  have hxN : x ∈ upstairsCut l.group (wordCatalogue Gamma l W D) :=
    (upstairsCut_eq_union l.group _).symm.subset (mem_iUnion₂.mpr ⟨_,hi,hx⟩)
  rw [←wordCatalogue_upstairs_eq Gamma l W D]
  rw [native_hull_eq_core_iff_full_stabilizer Gamma l (wordCatalogue Gamma l W D) x hxN hInt]
  constructor
  · intro hStab g
    let a := l.equivalence.symm g
    have hy : (g : PSL2) • x ∈ wordLineAt Gamma W (i.1,g*i.2) := by
      rw [wordLineAt_deck_mul]
      exact ⟨x,hx,rfl⟩
    apply (word_components_eq_iff_indexedChain Gamma l W D i (i.1,g*i.2) hx hy).mp
    rw [←wordCatalogue_upstairs_eq Gamma l W D]
    have he := (hStab a).symm.trans
      (nativeComponent_image l.group (wordCatalogue Gamma l W D) x hxN a)
    have ha : (a : SL(2,ℝ)) • x=(g : PSL2) • x := by
      rw [←CoherentLift.lift_action (Deck Gamma) l a]
      simp only [a,MulEquiv.apply_symm_apply]
    change connectedComponentIn _ x=connectedComponentIn _ ((a : SL(2,ℝ)) • x) at he
    rw [ha] at he
    exact he
  · intro hChain a
    let g := l.equivalence a
    have hy : (g : PSL2) • x ∈ wordLineAt Gamma W (i.1,g*i.2) := by
      rw [wordLineAt_deck_mul]
      exact ⟨x,hx,rfl⟩
    have he := (word_components_eq_iff_indexedChain Gamma l W D i (i.1,g*i.2) hx hy).mpr (hChain g)
    rw [←wordCatalogue_upstairs_eq Gamma l W D] at he
    have ha : (g : PSL2) • x=(a : SL(2,ℝ)) • x := CoherentLift.lift_action (Deck Gamma) l a x
    rw [ha] at he
    exact (nativeComponent_image l.group (wordCatalogue Gamma l W D) x hxN a).trans he.symm

end WP.V5.Local.WordLines
