import Papers.WP.Proof.Local.SupportCosets.Orbit

/-! A SINGLE actual deck conjugator and actual reference-subgroup coset
carry the entire original based tuple. This is not inferred from individual
closed-geodesic conjugacy data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.SupportCosets
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.FilledComponent WP.V5.Local.CutTree WP.V5.Local.Complement WP.V5.Local.TupleAnnular
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) {j : ℕ} (a : Fin j → PSL2)
  (hGamma : ∀ i, a i ∈ (sourceGroup B.surface h).val.group)
  (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
  (P : SupportingPieceClassics B hc)
include hGamma

theorem noncyclic_tuple_has_reference_conjugate
    (QH : QuotientGeometrySpecification (sourceGroup B.surface h))
    (hn : ¬IsCyclic (tupleGeneratedGroup a)) :
    ∃ (s : SupportCluster B hc h (shortBasedWords a) D) (g : Deck (sourceGroup B.surface h)),
      tupleGeneratedGroup a ≤
        ((referenceStabilizer B hc h (shortBasedWords a) D P s).map (MulAut.conj g).toMonoidHom).map
          (sourceGroup B.surface h).val.group.subtype := by
  obtain ⟨c,hcS,s,hs,hmeet⟩ := noncyclic_common_component_meets_support B hc h a hGamma D P hn
  let s' : SupportCluster B hc h (shortBasedWords a) D := ⟨s,hs⟩
  obtain ⟨g,hg⟩ := support_component_stabilizer_conjugate B hc h (shortBasedWords a) D P QH s' c hmeet
  refine ⟨s',g,?_⟩
  rwa [← hg]

/-- Once the physical support is fixed, two valid based reference carriers
for a noncyclic tuple yield the SAME actual subgroup coset. -/
theorem reference_coset_unique (hn : ¬IsCyclic (tupleGeneratedGroup a))
    (s : SupportCluster B hc h (shortBasedWords a) D) (g k : Deck (sourceGroup B.surface h))
    (hg : tupleGeneratedGroup a ≤
      ((referenceStabilizer B hc h (shortBasedWords a) D P s).map (MulAut.conj g).toMonoidHom).map
        (sourceGroup B.surface h).val.group.subtype)
    (hk : tupleGeneratedGroup a ≤
      ((referenceStabilizer B hc h (shortBasedWords a) D P s).map (MulAut.conj k).toMonoidHom).map
        (sourceGroup B.surface h).val.group.subtype) :
    (QuotientGroup.mk g : Deck (sourceGroup B.surface h) ⧸ referenceStabilizer B hc h (shortBasedWords a) D P s) =
      QuotientGroup.mk k := by
  have hCut := liftedInterior_subset_cutOpen B hc h (shortBasedWords a) D P s
    (referencePoint_mem B hc h (shortBasedWords a) D P s)
  let c0 := cutReferenceVertex B hc h (shortBasedWords a) D P s hCut
  have hS := referenceStabilizer_eq_cut B hc h (shortBasedWords a) D P s hCut
  obtain ⟨c,hcS,hcU⟩ := WP.V5.Local.CutSimplicity.noncyclic_based_tuple_unique_component B hc h a hGamma D P hn
  have hfix (b : Deck (sourceGroup B.surface h))
      (hb : tupleGeneratedGroup a ≤
        ((referenceStabilizer B hc h (shortBasedWords a) D P s).map (MulAut.conj b).toMonoidHom).map
          (sourceGroup B.surface h).val.group.subtype) :
      componentAction (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P) b c0 = c := by
    apply hcU
    rwa [componentStabilizer_move,← hS]
  have he := congrArg (componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P))
    ((hfix g hg).trans (hfix k hk).symm)
  rw [componentRegion_move,componentRegion_move,reference_region_eq_filled_component] at he
  exact set_orbit_cosets_eq_of_smul_eq _ _ g k he

end WP.V5.Local.SupportCosets
