import Papers.WP.Proof.Local.SupportConjugation.TupleWords
import Papers.WP.Proof.Local.NativeCoreDeck.Words

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular
open WP.External.HyperbolicPacking

lemma source_project_deck (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (g : Deck (sourceGroup S h)) (z : ℍ) (hz : z ∈ S.domain) :
    S.project ((g : PSL2) • z)=S.project z := by
  have hgz : (g : PSL2) • z ∈ S.domain := S.invariant (sourceDeckEquiv S g) z hz
  apply (S.fibers _ hgz _ hz).mpr
  refine ⟨(sourceDeckEquiv S g)⁻¹,?_⟩
  change (g : PSL2)⁻¹ • ((g : PSL2) • z)=z
  exact inv_smul_smul (g : PSL2) z

/-- The actual physical trace is unchanged under deck conjugation even for
a PARTIAL Nielsen-core source. Its true axial points lie in the true domain. -/
theorem core_word_trace_conjugate (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
    (g : Deck (sourceGroup S h)) (w : PSL2) (hw : w ∈ sourceDeck S) (hax : IsAxial w) :
    closedWordTrace S ((g : PSL2)*w*(g : PSL2)⁻¹)=closedWordTrace S w := by
  obtain ⟨a,ha,P,hP,ht⟩ := hax
  have ht' (t : ℝ) : ((g : PSL2)*w*(g : PSL2)⁻¹) • ((g : PSL2) • a t)=
      (g : PSL2) • a (t+P) := by simp only [mul_smul,inv_smul_smul,ht]
  have hDom (t : ℝ) : a t ∈ S.domain := by
    rw [hCore]
    apply CoreCover.axisSet_subset_core (sourceDeck S) w hw ⟨a,ha,P,hP,ht⟩
    rw [axisSet_eq_range w a ha P hP ht]
    exact mem_range_self t
  rw [closedWordTrace,closedWordTrace,
    axisSet_eq_range _ (fun t => (g : PSL2) • a t) ((isometry_smul ℍ (g : PSL2)).comp ha) P hP ht',
    axisSet_eq_range w a ha P hP ht,←Set.range_comp,←Set.range_comp]
  apply congrArg Set.range
  funext t
  exact source_project_deck S h g (a t) (hDom t)

/-- Literal based-word graph, with no root/class selector and no chosen
carrier. Parabolics contribute no fictitious closed geodesic. -/
def wordGraph (S : QuotientSurface.{u}) {j : ℕ} (a : Fin j → PSL2) : Set S.Point :=
  ⋃ w : axialWords (shortBasedWords a), closedWordTrace S w.val

/-- Exact graph covariance on the SAME actual finite core. -/
theorem core_wordGraph_conjugate (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S)) {j : ℕ}
    (a : Fin j → PSL2) (ha : ∀ i, a i ∈ sourceDeck S) (g : Deck (sourceGroup S h)) :
    wordGraph S (fun i => (g : PSL2)*a i*(g : PSL2)⁻¹)=wordGraph S a := by
  have he : shortBasedWords (fun i => (g : PSL2)*a i*(g : PSL2)⁻¹)=
      conjugateWords (g : PSL2) (shortBasedWords a) := (conjugate_shortBasedWords _ _).symm
  unfold wordGraph
  rw [he]
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨w,hp⟩
    let v := (axialWordEquiv (sourceGroup S h) g (shortBasedWords a)).symm w
    have hv := (axialWordEquiv (sourceGroup S h) g (shortBasedWords a)).apply_symm_apply w
    have htrace := core_word_trace_conjugate S h hCore g v.val
      (shortBasedWords_mem_group a _ ha v.val (Finset.mem_filter.mp v.property).1)
      (Finset.mem_filter.mp v.property).2
    have hw : (g : PSL2)*v.val*(g : PSL2)⁻¹=w.val := congrArg Subtype.val hv
    rw [hw] at htrace
    exact ⟨v,htrace ▸ hp⟩
  · rintro ⟨w,hp⟩
    refine ⟨axialWordEquiv (sourceGroup S h) g (shortBasedWords a) w,?_⟩
    exact (core_word_trace_conjugate S h hCore g w.val
      (shortBasedWords_mem_group a _ ha w.val (Finset.mem_filter.mp w.property).1)
      (Finset.mem_filter.mp w.property).2).symm ▸ hp

end WP.V5.Local.SupportConjugation
