import Papers.WP.Proof.Local.CyclicCosets.UniqueVertex
import Papers.WP.Proof.Local.SupportCosets.TupleCoset
import Papers.WP.Proof.Local.RootClosed.Reference

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u v w
open Set
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.CyclicCosets
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.CutTree WP.V5.Local.TupleAnnular WP.V5.Local.CyclicSupport
open WP.V5.Local.FilledComponent WP.V5.Local.SupportCosets
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
  {j : ℕ} (a : Fin j → PSL2) (hj : 0 < j)
  (ha : ∀ i, IsPrimitiveIn (sourceGroup B.surface h).val.group (a i)) (hcyc : IsCyclic (tupleGeneratedGroup a))
  (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a)) (w0 : axialWords (shortBasedWords a))

include hj ha hcyc

theorem cyclic_root_mem_generated : ((D w0).root.deck : PSL2) ∈ tupleGeneratedGroup a := by
  obtain ⟨i,hi,hpair⟩ := cyclic_tuple_generated_by_entry _ a hj ha hcyc
  have hWords (w : PSL2) (hw : w ∈ shortBasedWords a) : w ∈ Subgroup.zpowers (a i) :=
    hi ▸ WP.V5.Local.CarrierWords.shortBasedWords_mem_generated a w hw
  rcases cyclic_word_root_eq_or_inverse B h (shortBasedWords a) D (a i) (ha i) hWords w0 with he | he
  · rw [he]; exact tuple_atom_mem a i
  · rw [he]; exact (tupleGeneratedGroup a).inv_mem (tuple_atom_mem a i)

variable (P : SupportingPieceClassics B hc)
  (hNS : ¬SimpleTrace B (closedWordClass B.surface hc h B.curves (shortBasedWords a) D w0))
include hNS

theorem cyclic_nonsimple_common_component_unique
    (c d : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P))
    (hcCarry : tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P) c).map (sourceGroup B.surface h).val.group.subtype)
    (hdCarry : tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P) d).map (sourceGroup B.surface h).val.group.subtype) : c = d := by
  have hRoot := cyclic_root_mem_generated B h a hj ha hcyc D w0
  have hFix (v : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P))
      (hV : tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P) v).map (sourceGroup B.surface h).val.group.subtype) :
      (D w0).root.deck ∈ componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P) v := by
    obtain ⟨b,hb,he⟩ := Subgroup.mem_map.mp (hV hRoot)
    have he' : b = (D w0).root.deck := Subtype.ext he
    exact he' ▸ hb
  exact nonsimple_axis_common_vertex_unique B hc h (fullCutClass B hc h (shortBasedWords a) D P)
    (fullCutClass_simple B hc h (shortBasedWords a) D P)
    (WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h (shortBasedWords a) D P)
    (D w0).root hNS c d (hFix c hcCarry) (hFix d hdCarry)

theorem cyclic_nonsimple_component_normalizer
    (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P))
    (hCarry : tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P) c).map (sourceGroup B.surface h).val.group.subtype) :
    Subgroup.normalizer (componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P) c) =
      componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P) c := by
  obtain ⟨b,hb,he⟩ := Subgroup.mem_map.mp (hCarry (cyclic_root_mem_generated B h a hj ha hcyc D w0))
  have he' : b = (D w0).root.deck := Subtype.ext he
  exact normalizer_eq_of_contains_nonsimple_axis B hc h (fullCutClass B hc h (shortBasedWords a) D P)
    (fullCutClass_simple B hc h (shortBasedWords a) D P)
    (WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h (shortBasedWords a) D P) (D w0).root hNS c (he' ▸ hb)

theorem cyclic_nonsimple_reference_coset_unique
    (s : SupportCluster B hc h (shortBasedWords a) D) (g k : Deck (sourceGroup B.surface h))
    (hg : tupleGeneratedGroup a ≤ ((referenceStabilizer B hc h (shortBasedWords a) D P s).map (MulAut.conj g).toMonoidHom).map (sourceGroup B.surface h).val.group.subtype)
    (hk : tupleGeneratedGroup a ≤ ((referenceStabilizer B hc h (shortBasedWords a) D P s).map (MulAut.conj k).toMonoidHom).map (sourceGroup B.surface h).val.group.subtype) :
    (QuotientGroup.mk g : Deck (sourceGroup B.surface h) ⧸ referenceStabilizer B hc h (shortBasedWords a) D P s) = QuotientGroup.mk k := by
  have hCut := liftedInterior_subset_cutOpen B hc h (shortBasedWords a) D P s (referencePoint_mem B hc h (shortBasedWords a) D P s)
  let c0 := cutReferenceVertex B hc h (shortBasedWords a) D P s hCut
  have hS := referenceStabilizer_eq_cut B hc h (shortBasedWords a) D P s hCut
  have hFix (b : Deck (sourceGroup B.surface h))
      (hb : tupleGeneratedGroup a ≤ ((referenceStabilizer B hc h (shortBasedWords a) D P s).map (MulAut.conj b).toMonoidHom).map (sourceGroup B.surface h).val.group.subtype) :
      tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P) (componentAction _ _ b c0)).map (sourceGroup B.surface h).val.group.subtype := by
    rwa [componentStabilizer_move,← hS]
  have heV := cyclic_nonsimple_common_component_unique B hc h a hj ha hcyc D w0 P hNS
    (componentAction _ _ g c0) (componentAction _ _ k c0) (hFix g hg) (hFix k hk)
  have heR := congrArg (componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P)) heV
  rw [componentRegion_move,componentRegion_move,reference_region_eq_filled_component] at heR
  exact set_orbit_cosets_eq_of_smul_eq _ _ g k heR

omit hj ha hcyc hNS

universe z
variable {G : Type z} [Group G]

theorem normalizer_self_of_equiv_image (H : Subgroup G) (e : G ≃* G)
    (hSelf : Subgroup.normalizer (H.map e.toMonoidHom) = H.map e.toMonoidHom) : Subgroup.normalizer H = H := by
  apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
  rw [Subgroup.map_equiv_normalizer_eq]
  exact hSelf

end WP.V5.Local.CyclicCosets
