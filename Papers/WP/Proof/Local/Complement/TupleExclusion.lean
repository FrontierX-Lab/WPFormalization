import Papers.WP.Proof.Local.CutSimplicity.ActualCommonComponent
import Papers.WP.Proof.Local.Complement.WordPeripheral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.Complement
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.CoreEnds WP.V5.Local.RankTwo
open WP.V5.Local.TupleAnnular WP.V5.Local.FullWordCut WP.V5.Local.WordClusters
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) {j : ℕ} (a : Fin j → PSL2)
  (hGamma : ∀ i, a i ∈ (sourceGroup B.surface h).val.group)
  (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
  (P : SupportingPieceClassics B hc)
include hGamma

/-- Paper-specific actual complement exclusion: a noncyclic ORIGINAL tuple
has a noncommuting ORIGINAL pair, and B∪B² contains all four required words.
No peripheral/generation/common-coset conclusion is an input field. -/
theorem noncyclic_component_not_complementary
    (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P))
    (hle : tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h)
      (fullCutAxes B hc h (shortBasedWords a) D P) c).map (sourceGroup B.surface h).val.group.subtype)
    (hn : ¬IsCyclic (tupleGeneratedGroup a)) :
    ¬Complementary B hc h (shortBasedWords a) D P c := by
  intro hcomp
  let Gamma := sourceGroup B.surface h
  let cut := fullCutAxes B hc h (shortBasedWords a) D P
  let S := componentStabilizer Gamma cut c
  obtain ⟨i,k,hik⟩ := noncyclic_tuple_has_noncommuting_entries Gamma a hGamma hn
  let u : Deck Gamma := ⟨a i,hGamma i⟩
  let v : Deck Gamma := ⟨a k,hGamma k⟩
  have hne : ¬Commute u v := by
    intro hh
    exact hik (congrArg (fun g : Deck Gamma => (g : PSL2)) hh.eq)
  have hletters (t : Fin j) : a t ∈ basedLetters a :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩)
  have hInvLetters : (a k)⁻¹ ∈ basedLetters a :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
  have hmem (g : Deck Gamma) (hg : (g : PSL2) ∈ tupleGeneratedGroup a) : g ∈ S := by
    obtain ⟨d,hd,he⟩ := Subgroup.mem_map.mp (hle hg)
    have he' : d = g := Subtype.ext he
    exact he' ▸ hd
  have hu : u ∈ S := hmem u (Subgroup.subset_closure (hletters i))
  have hv : v ∈ S := hmem v (Subgroup.subset_closure (hletters k))
  have huW : (u : PSL2) ∈ shortBasedWords a := Finset.mem_union_left _ (hletters i)
  have hvW : (v : PSL2) ∈ shortBasedWords a := Finset.mem_union_left _ (hletters k)
  have huvW : ((u*v : Deck Gamma) : PSL2) ∈ shortBasedWords a :=
    Finset.mem_union_right _ (Finset.mem_mul.mpr ⟨a i,hletters i,a k,hletters k,rfl⟩)
  have huvInvW : ((u*v⁻¹ : Deck Gamma) : PSL2) ∈ shortBasedWords a :=
    Finset.mem_union_right _ (Finset.mem_mul.mpr ⟨a i,hletters i,(a k)⁻¹,hInvLetters,rfl⟩)
  have huNe : u ≠ 1 := by
    intro he
    apply hne
    rw [he]
    change 1*v=v*1
    simp
  have hvNe : v ≠ 1 := by
    intro he
    apply hne
    rw [he]
    change u*1=1*u
    simp
  have hpNe := noncommuting_products_ne_one u v hne
  have hs := WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h (shortBasedWords a) D P
  have hgeo := Classical.cut_component_geometry Gamma cut hs c
  exact actual_pair_not_all_ambient_peripheral Gamma u v (componentClosure Gamma cut c)
    isClosed_closure hgeo.1 (componentClosure_nonempty Gamma cut c)
    (twoGenerator_componentClosure_invariant Gamma cut c u v hu hv) hne
    (complementary_word_peripheral B hc h (shortBasedWords a) D P c hcomp u huW hu huNe)
    (complementary_word_peripheral B hc h (shortBasedWords a) D P c hcomp v hvW hv hvNe)
    (complementary_word_peripheral B hc h (shortBasedWords a) D P c hcomp (u*v) huvW (S.mul_mem hu hv) hpNe.1)
    (complementary_word_peripheral B hc h (shortBasedWords a) D P c hcomp (u*v⁻¹) huvInvW
      (S.mul_mem hu (S.inv_mem hv)) hpNe.2)

/-- Genuine progress past a merely elliptic/complementary vertex: the same
unique common component MUST meet a genuine actual filled cluster interior.
The further component-equality/coset and slot dictionaries remain separate. -/
theorem noncyclic_common_component_meets_support
    (hn : ¬IsCyclic (tupleGeneratedGroup a)) :
    ∃ c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P),
      (tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h)
        (fullCutAxes B hc h (shortBasedWords a) D P) c).map (sourceGroup B.surface h).val.group.subtype) ∧
      ∃ (s : Cluster B hc h (shortBasedWords a) D) (hs : Nonannular B hc h (shortBasedWords a) D s),
        ((componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P) c) ∩
          (B.surface.project ⁻¹' ((clusterSupport B hc h (shortBasedWords a) D P s hs).piece.point ''
            intrinsicInterior (clusterSupport B hc h (shortBasedWords a) D P s hs).piece.model))).Nonempty := by
  obtain ⟨c,hc1,hc2⟩ := WP.V5.Local.CutSimplicity.noncyclic_based_tuple_unique_component B hc h a hGamma D P hn
  refine ⟨c,hc1,?_⟩
  by_contra hNo
  have hcomp : Complementary B hc h (shortBasedWords a) D P c := by
    intro s hs
    apply Set.disjoint_left.mpr
    intro z hzR hzU
    exact hNo ⟨s,hs,z,hzR,hzU⟩
  exact noncyclic_component_not_complementary B hc h a hGamma D P c hc1 hn hcomp

end WP.V5.Local.Complement
