import Papers.WP.Proof.Local.SingletonTuple.Graph
import Papers.WP.Proof.Spectral.SingletonCarrier.Image
import Papers.WP.Proof.Local.SupportEquivalence.Equivalence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.SingletonFilling
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.SupportConjugation WP.V5.Local.TupleAnnular WP.V5.Local.CyclicSupport
open WP.V5.Local.RootClosed WP.V5.Stage1.SingletonCarrier WP.V5.Stage1.PrimitiveNetwork
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry

/-- The literal short-word catalogue of one ACTUAL primitive positive axis
is exactly its original closed-geodesic class, independently of all roots. -/
theorem singleton_short_catalogue (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (a : PSLAxis (sourceGroup B.surface h))
    (E : WordRootFamily (sourceGroup B.surface h)
      (shortBasedWords (fun _ : Fin 1 => (a.deck : PSL2)))) :
    catalog B hc h _ E={B.curves.classOf (axisToSource B.surface hc h a)} := by
  let c : PSL2 := a.deck
  have hp : IsPrimitiveIn (sourceGroup B.surface h).val.group c :=
    (native_primitive_iff_psl _ _).mp (axis_native_primitive _ a)
  let w0 : axialWords (shortBasedWords (fun _ : Fin 1 => c)) :=
    ⟨c, Finset.mem_filter.mpr ⟨WP.V5.SingletonTuple.generator_mem_singleton_short_words c,
      WP.V5.Local.CuspLabels.axis_isAxial a⟩⟩
  have hr := cyclic_word_root_eq_or_inverse B h _ E c hp
    (WP.V5.SingletonTuple.singleton_short_words_cyclic c) w0
  have he : pslConjugateOrInverse (E w0).root.deck a.deck := by
    refine ⟨1, ?_⟩
    simp only [one_mul, inv_one, mul_one]
    rcases hr with hr | hr
    · left
      exact Subtype.ext hr.symm
    · right
      apply Subtype.ext
      change c = ((E w0).root.deck : PSL2)⁻¹
      rw [hr, inv_inv]
  have hclass : closedWordClass B.surface hc h B.curves _ E w0=
      B.curves.classOf (axisToSource B.surface hc h a) := by
    apply (B.curves.class_eq_iff _ _).mpr
    exact (conjugacy_transport B.surface h _ _).mp he
  rw [cyclic_catalog_singleton B hc h _ E c hp
    (WP.V5.SingletonTuple.singleton_short_words_cyclic c) w0, hclass]

/-- A singleton's actual supporting image exists exactly in the nonsimple
branch and is the genuine original minimum; no support decoder is used. -/
theorem singleton_filled_images_iff (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (SP : SupportingPieceClassics B hc) (l : SL2Lift (sourceDeck B.surface))
    (gamma : B.curves.Primitive) (Y : Set B.surface.Point) :
    Y ∈ filledImages B hc SP {gamma} ↔
      ∃hns : ¬SimpleTrace B gamma,
        (actualNonsimpleSupport B hc l gamma hns).piece.point ''
          intrinsicInterior (actualNonsimpleSupport B hc l gamma hns).piece.model=Y := by
  conv_lhs => rw [←singleCatalogue B h gamma hc, filledImages_word_catalog]
  constructor
  · rintro ⟨s, hY⟩
    have hSingle : clusterCurves B hc h (singleWord B h gamma) (singleRoots B h gamma) s.val={gamma} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      have hall : ∀delta∈clusterCurves B hc h (singleWord B h gamma) (singleRoots B h gamma) s.val,
          delta=gamma := by
        intro delta hd
        obtain ⟨i, _hi, he⟩ := Finset.mem_image.mp hd
        have hm : catalogCurve B hc h (singleWord B h gamma) (singleRoots B h gamma) i∈
            catalog B hc h (singleWord B h gamma) (singleRoots B h gamma) :=
          ((catalog B hc h (singleWord B h gamma) (singleRoots B h gamma)).equivFin.symm i).property
        rw [singleCatalogue B h gamma hc, Finset.mem_singleton] at hm
        exact he.symm.trans hm
      obtain ⟨delta, hd⟩ := clusterCurves_nonempty B hc h _ _ s.val
      exact ⟨(hall delta hd) ▸ hd, hall⟩
    have hns : ¬SimpleTrace B gamma := by
      rcases s.property with hcard | ⟨delta, hd, hns⟩
      · rw [hSingle, Finset.card_singleton] at hcard
        omega
      · have he : delta=gamma := by rwa [hSingle, Finset.mem_singleton] at hd
        exact he ▸ hns
    exact ⟨hns, (singleton_cluster_image_eq_actual B hc h _ _ SP s l gamma hns hSingle).symm.trans hY.symm⟩
  · rintro ⟨hns, hY⟩
    exact ⟨singleSupportCluster B h gamma hc hns,
      hY.symm.trans (single_word_filledInterior_eq_actual B hc h SP l gamma hns).symm⟩

end WP.V5.SingletonFilling
