import Papers.WP.Proof.Local.PhysicalReindex.Native

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CarrierPartition
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.RootClosed
open WP.External.HyperbolicPacking

/-- Two actual primitive axis roots of the SAME word differ at most by
orientation. No new root choice or primitive-root identity is assumed. -/
theorem word_root_deck_eq_or_inverse (Gamma : SurfaceGroup) {w : PSL2}
    (D E : WordRootData Gamma w) :
    D.root.deck=E.root.deck ∨ D.root.deck=E.root.deck⁻¹ := by
  have hp : D.root.deck^D.multiplicity=E.root.deck^E.multiplicity :=
    Subtype.ext (D.power_eq.trans E.power_eq.symm)
  have hm : D.root.deck^D.multiplicity ∈ Subgroup.zpowers E.root.deck := by
    rw [hp]
    exact (Subgroup.zpowers E.root.deck).pow_mem (Subgroup.mem_zpowers _) _
  have hr := primitive_cyclic_root_closed Gamma E.root.deck D.root.deck
    (axis_native_primitive Gamma E.root) D.multiplicity D.multiplicity_pos hm
  have hpsl : (D.root.deck : PSL2) ∈ Subgroup.zpowers (E.root.deck : PSL2) := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hr
    exact Subgroup.mem_zpowers_iff.mpr ⟨n,congrArg (fun a : Deck Gamma => (a : PSL2)) hn⟩
  rcases WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse Gamma.val.group
    E.root.deck.property ((native_primitive_iff_psl Gamma _).mp (axis_native_primitive Gamma D.root)) hpsl with he | he
  · exact Or.inl (Subtype.ext he)
  · exact Or.inr (Subtype.ext he)

/-- The literal ORIGINAL primitive closed-geodesic class of a word is
independent of its ordinary root data, not merely its numerical length or
projected trace union. This preserves the unoriented source class convention. -/
theorem closedWordClass_root_independent (S : QuotientSurface.{u})
    (hc : S.domain=univ) (h : DeckRegularity S) (C : PrimitiveGeometry.{u,v} S)
    (W : Finset PSL2) (D E : WordRootFamily (sourceGroup S h) W) (w : axialWords W) :
    closedWordClass S hc h C W D w=closedWordClass S hc h C W E w := by
  symm
  apply (C.class_eq_iff (axisToSource S hc h (E w).root) (axisToSource S hc h (D w).root)).mpr
  apply (conjugacy_transport S h (E w).root.deck (D w).root.deck).mp
  refine ⟨1,?_⟩
  simpa only [one_mul,mul_one,inv_one] using word_root_deck_eq_or_inverse (sourceGroup S h) (D w) (E w)

/-- Exact catalogue equality, including classes and all inherited finite
cluster indices; root choices do not alter the geometric carrier family. -/
theorem closedWordCatalog_root_independent (S : QuotientSurface.{u})
    (hc : S.domain=univ) (h : DeckRegularity S) (C : PrimitiveGeometry.{u,v} S)
    (W : Finset PSL2) (D E : WordRootFamily (sourceGroup S h) W) :
    closedWordCatalog S hc h C W D=closedWordCatalog S hc h C W E := by
  apply Finset.image_congr
  intro w _hw
  exact closedWordClass_root_independent S hc h C W D E w

end WP.V5.Local.CarrierPartition
