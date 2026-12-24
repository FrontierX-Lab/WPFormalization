import Papers.WP.Proof.Geometry.ActualFiniteCutCusp.FiniteGeneration
import Papers.WP.Proof.Local.DisjointCarriers.ActualStableReferencePants

/-! Finiteness of the genuine component deck group using reference pants of
the stable component type. Only the complete reference, its peripheral system
and one pants decomposition enter the marked-point argument. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.RecordsProof
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.CutComponentFamily
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open IntrinsicBoundary OriginalBD WP.Geometry.HyperbolicCusps

/-- Finite generation and noncyclicity for each actual component of a finite cut. -/
theorem weak_cut_SL_finite_type
    (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface)) (F : Finset (Classes.Primitive l.group))
    (hs : let := source_lift_free B.surface l
      ∀ a ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)))
    (hd : let := source_lift_free B.surface l
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (z : ℍ) (hz : z ∈ cutOpen l.group F) :
    (pieceGroup l.group F z).FG ∧ ¬ IsCyclic (pieceGroup l.group F z) := by
  classical
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let Q := borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd
  have st : WP.Stable Q.genus (Q.cusps + Q.boundaries) := by
    have hst := geometric_stability l.group F z hz (source_lift_finite_area B.surface hc l) hs hd
    change 2 < 2 * Q.genus + (Q.cusps + Q.boundaries)
    simpa only [Q, OriginalBD.borderedGeometry, Nat.add_assoc] using hst
  obtain ⟨R, P, D, _⟩ :=
    WP.V5.Stage1.DisjointCarriers.exists_actual_reference_pants_with_cuff_lengths
      Q.genus (Q.cusps + Q.boundaries) st ⟨fun _ => 1, fun _ => zero_lt_one⟩ (fun _ => 0)
  let : Finite (ParabolicCuspClass (pieceGroup l.group F z)) :=
    finite_finiteCutCuspClasses l.group F z hz (source_lift_finite_area B.surface hc l)
  let := Fintype.ofFinite (ParabolicCuspClass (pieceGroup l.group F z))
  let beta : Fin Q.cusps ≃ ParabolicCuspClass (pieceGroup l.group F z) :=
    (Fintype.equivFinOfCardEq (α := ParabolicCuspClass (pieceGroup l.group F z))
      (n := Q.cusps) (by exact Nat.card_eq_fintype_card.symm)).symm
  let L :=
    Fin.append (fun _ : Fin Q.cusps => (0 : ℝ)) (nativeBoundary B hc h l F hs hd z hz).lengths
  obtain ⟨_M, rho, _C, _hRep, hImage⟩ :=
    exists_native_labelled_marked_point B hc h l F hs hd z hz beta R P D (Equiv.refl _) L (by rfl)
  let Gamma := WP.V5.ActualCutFibre.cutSurface (sourceGroup B.surface h) l F z
  have he : markedImage rho = Gamma := hImage
  have hfg : Gamma.val.group.FG := he ▸
    WP.V5.SignedWPPointGap.markedImage_fg_of_reference P L rho
      (WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated
        R.val R.property.2)
  have hnc : ¬ IsCyclic (Deck Gamma) := he ▸
    WP.V5.SignedWPPointGap.markedImage_noncyclic_of_reference P L rho
      (WP.V5.Local.Representation.deck_not_isCyclic_of_finite_area R.val R.property.2)
  let lH := componentLift B h l F z
  constructor
  · let : Group.FG (Deck Gamma) := (Group.fg_iff_subgroup_fg _).mpr hfg
    let : Group.FG lH.group := Group.fg_of_surjective
      (f := lH.equivalence.symm.toMonoidHom) lH.equivalence.symm.surjective
    change lH.group.FG
    exact (Group.fg_iff_subgroup_fg lH.group).mp inferInstance
  · intro hcyc
    let : IsCyclic lH.group := by change IsCyclic (pieceGroup l.group F z); exact hcyc
    exact hnc (isCyclic_of_surjective lH.equivalence lH.equivalence.surjective)

end WP.V5.Spectral.RecordsProof
