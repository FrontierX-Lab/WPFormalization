import Papers.WP.Proof.Local.CyclicSupport.Algebra
import Papers.WP.Proof.Local.RootClosed.Primitive
import Papers.WP.Proof.Local.CarrierWords.Catalog

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CyclicSupport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.CarrierWords WP.V5.Local.WordClusters
open WP.V5.Local.RootClosed
open WP.External.HyperbolicPacking

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)

theorem cyclic_word_root_eq_or_inverse (c : PSL2) (hPrim : IsPrimitiveIn (sourceGroup B.surface h).val.group c)
    (hW : ∀ w ∈ W, w ∈ Subgroup.zpowers c) (w : axialWords W) :
    ((D w).root.deck : PSL2) = c ∨ ((D w).root.deck : PSL2) = c⁻¹ := by
  let cD : Deck (sourceGroup B.surface h) := ⟨c,hPrim.1⟩
  have hcD : NativePrimitive (sourceGroup B.surface h) cD := (native_primitive_iff_psl _ cD).mpr hPrim
  have hPow : (D w).root.deck ^ (D w).multiplicity ∈ Subgroup.zpowers cD := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hW w.val (Finset.mem_filter.mp w.property).1)
    exact Subgroup.mem_zpowers_iff.mpr ⟨n,Subtype.ext (hn.trans (D w).power_eq.symm)⟩
  have hRoot := primitive_cyclic_root_closed _ cD (D w).root.deck hcD _ (D w).multiplicity_pos hPow
  have hRootPSL : ((D w).root.deck : PSL2) ∈ Subgroup.zpowers c := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hRoot
    exact Subgroup.mem_zpowers_iff.mpr ⟨n,congrArg (fun a : Deck (sourceGroup B.surface h) => (a : PSL2)) hn⟩
  exact WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse _ hPrim.1
    ((native_primitive_iff_psl _ _).mp (axis_native_primitive _ (D w).root)) hRootPSL

theorem cyclic_closed_word_class_eq (c : PSL2) (hPrim : IsPrimitiveIn (sourceGroup B.surface h).val.group c)
    (hW : ∀ w ∈ W, w ∈ Subgroup.zpowers c) (w w0 : axialWords W) :
    closedWordClass B.surface hc h B.curves W D w = closedWordClass B.surface hc h B.curves W D w0 := by
  have hr := cyclic_word_root_eq_or_inverse B h W D c hPrim hW w
  have hr0 := cyclic_word_root_eq_or_inverse B h W D c hPrim hW w0
  have he : pslConjugateOrInverse (D w).root.deck (D w0).root.deck := by
    refine ⟨1,?_⟩
    simp only [one_mul,inv_one,mul_one]
    rcases hr with hr | hr <;> rcases hr0 with hr0 | hr0
    · left; exact Subtype.ext (hr0.trans hr.symm)
    · right; apply Subtype.ext
      change ((D w0).root.deck : PSL2) = ((D w).root.deck : PSL2)⁻¹
      rw [hr0,hr]
    · right; apply Subtype.ext
      change ((D w0).root.deck : PSL2) = ((D w).root.deck : PSL2)⁻¹
      rw [hr0,hr,inv_inv]
    · left; exact Subtype.ext (hr0.trans hr.symm)
  exact (B.curves.class_eq_iff (axisToSource B.surface hc h (D w).root)
    (axisToSource B.surface hc h (D w0).root)).mpr ((conjugacy_transport B.surface h _ _).mp he)

theorem cyclic_catalog_singleton (c : PSL2) (hPrim : IsPrimitiveIn (sourceGroup B.surface h).val.group c)
    (hW : ∀ w ∈ W, w ∈ Subgroup.zpowers c) (w0 : axialWords W) :
    catalog B hc h W D = {closedWordClass B.surface hc h B.curves W D w0} := by
  apply Finset.Subset.antisymm
  · intro q hq
    obtain ⟨w,hw⟩ := catalog_class_has_word B hc h W D q hq
    rw [Finset.mem_singleton,← hw]
    exact cyclic_closed_word_class_eq B hc h W D c hPrim hW w w0
  · intro q hq
    rw [Finset.mem_singleton] at hq
    rw [hq]
    exact Finset.mem_image.mpr ⟨w0,Finset.mem_univ _,rfl⟩

end WP.V5.Local.CyclicSupport
