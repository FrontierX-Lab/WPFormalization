import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.AxialCoreMeet
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.TotalOrbitTopology
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.ActualFiniteTypeRepresentations
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.BoundaryFrontierBorel
import Papers.WP.Proof.Local.T0.PSLActionGeometry
import Mathlib.Topology.Sequences

/-! The original full geometric and labelled orbit of a fixed representation
is closed. Compactness is used only after changing a conjugating frame by a
true deck element of the fixed represented group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.WPSource WP.V5.Local.CoreCover WP.V5.Local.FullWordCut WP.V5.Stage1
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Spectral.QuotientConjugacyProof (isAxial_conjugate)

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))

private theorem has_axial_evaluation (rho : TotalRepresentation P Z) :
    ∃ (b : Deck R.val) (z : ℍ), IsAxial (rho.val.2.hom b) ∧ z ∈ axisSet (rho.val.2.hom b) := by
  have hA : (axialUnion rho.val.2.hom.range).Nonempty := by
    by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    have hsub := hull_minimal (axialUnion rho.val.2.hom.range) ∅ isClosed_empty
      (by intro a ha s t hs; exact hs.elim) (he ▸ Subset.rfl)
    obtain ⟨z,hz⟩ := rho.property.core_interior_nonempty
    exact hsub (interior_subset hz)
  obtain ⟨z,hz⟩ := hA
  obtain ⟨g,hz⟩ := mem_iUnion.mp hz
  obtain ⟨hg,hz⟩ := mem_iUnion.mp hz
  obtain ⟨b,hb⟩ := g.property
  exact ⟨b,z,hb.symm ▸ hg,hb.symm ▸ hz⟩

set_option maxHeartbeats 1000000 in
-- The compact normalization and finite-word limit proof share one elaboration context.
private theorem limits_of_fixed_total_marking_orbit
    (rho tau : TotalRepresentation P Z) (u : ℕ → TotalRepresentation P Z)
    (hu : ∀ j, TotalMarkingOrbit rho (u j)) (ht : Tendsto u atTop (𝓝 tau)) :
    TotalMarkingOrbit rho tau := by
  classical
  have hL : Tendsto (fun j => (u j).val.1) atTop (𝓝 tau.val.1) :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp ht
  have hLc : Tendsto (fun j => (u j).val.1) atTop (𝓝 rho.val.1) :=
    tendsto_const_nhds.congr' (.of_forall fun j => (hu j).1)
  have hGroup := WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated
    R.val R.property.2
  let : Group.FG (Deck R.val) := (Group.fg_iff_subgroup_fg _).mpr hGroup
  obtain ⟨s,hS,hFin⟩ := Group.fg_iff.mp (show Group.FG (Deck R.val) from inferInstance)
  let r : FaithfulDiscreteRepresentation R :=
    ⟨rho.val.2,rho.property.faithful,rho.property.discrete⟩
  let G := representedSurface R r
  let E := representedDeckEquiv R r
  let l := CoherentLift.surfaceLift G
  let : DiscreteTopology (Deck G) := G.property.1
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck G) l
  let : IsCancelSMul (Deck G) ℍ :=
    CoherentLift.native_free_of_torsionFree (Deck G) G.property.2
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck G) l
  let : Group.FG (Deck G) := Group.fg_of_surjective E.surjective
  have hFG : (Deck G).FG := (Group.fg_iff_subgroup_fg _).mp inferInstance
  have hNC : ¬IsCyclic (Deck G) := by
    intro hC
    let := hC
    exact deck_not_isCyclic_of_finite_area R.val R.property.2
      (isCyclic_of_injective E.toMonoidHom E.injective)
  have hChoose (j : ℕ) : ∃ a : MulAut (Deck R.val), GeometricMarkingChange P a ∧
      ∃ c : PSL2, ∀ b : Deck R.val, (u j).val.2.hom b = c⁻¹*rho.val.2.hom (a b)*c :=
    (hu j).2
  choose a ha c hc using hChoose
  obtain ⟨b,z,hb,hz⟩ := has_axial_evaluation P Z tau
  obtain ⟨f,hf,hfZ,hfAx⟩ := actual_representation_axis_point_continues tau.val.2 b hb z hz
  let x (j : ℕ) := f (u j).val.2
  have hRep : Tendsto (fun j => (u j).val.2) atTop (𝓝 tau.val.2) :=
    (continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp ht
  have hX : Tendsto x atTop (𝓝 z) := hfZ ▸ hf.tendsto.comp hRep
  have hEval (w : Deck R.val) :
      Tendsto (fun j => (u j).val.2.hom w) atTop (𝓝 (tau.val.2.hom w)) :=
    (continuous_representation_evaluation R w).continuousAt.tendsto.comp hRep
  let B := dist z (tau.val.2.hom b • z) + 1
  let B₀ := dist z UpperHalfPlane.I + 1
  have hDis : ∀ᶠ j in atTop, dist (x j) ((u j).val.2.hom b • x j) ≤ B :=
    ((tendsto_order.mp (hX.dist ((hEval b).smul hX))).2 B (by dsimp [B]; linarith)).mono
      (fun _ h => h.le)
  have hOrigin : ∀ᶠ j in atTop, dist (x j) UpperHalfPlane.I ≤ B₀ :=
    ((tendsto_order.mp (hX.dist tendsto_const_nhds)).2 B₀ (by dsimp [B₀]; linarith)).mono
      (fun _ h => h.le)
  obtain ⟨K,hK,hKC⟩ := exists_compact_short_axis_representatives (Deck G) l hFG hNC B
  have hMove : ∀ᶠ j in atTop, ∃ d : Deck G, (d : PSL2) • (c j • x j) ∈ K := by
    filter_upwards [hRep.eventually hfAx,hDis] with j hj hD
    let e := E (a j b)
    have hE : (e : PSL2) = c j * (u j).val.2.hom b * (c j)⁻¹ := by
      change rho.val.2.hom (a j b) = _
      rw [hc j b]
      group
    have hAx : IsAxial (e : PSL2) := hE.symm ▸ isAxial_conjugate _ _ hj.1
    have hPt : c j • x j ∈ axisSet (e : PSL2) := by
      rw [hE,axisSet_conjugate]
      exact ⟨x j,hj.2,rfl⟩
    apply hKC e (c j • x j) hAx hPt
    rw [hE]
    simpa only [mul_smul,inv_smul_smul,(isometry_smul ℍ (c j)).dist_eq] using hD
  let d (j : ℕ) : Deck G := if hj : ∃ w : Deck G, (w : PSL2) • (c j • x j) ∈ K
    then hj.choose else 1
  let y (j : ℕ) := (d j : PSL2) * c j
  let F : Set PSL2 := (fun g : PSL2 => g • UpperHalfPlane.I) ⁻¹' cthickening B₀ K
  have hF : IsCompact F := WP.V5.RootedHolonomy.isProperMap_psl_smul_I.isCompact_preimage
    hK.cthickening
  have hY : ∀ᶠ j in atTop, y j ∈ F := by
    filter_upwards [hMove,hOrigin] with j hDj hBj
    have hDmem : (d j : PSL2) • (c j • x j) ∈ K := by
      simpa only [d,dite_eq_left hDj] using hDj.choose_spec
    apply mem_cthickening_of_dist_le _ (y j • x j) B₀ K
    · simpa only [y,mul_smul] using hDmem
    · rw [(isometry_smul ℍ (y j)).dist_eq,dist_comm]
      exact hBj
  obtain ⟨C,_,φ,hφ,hYlim⟩ := hF.isSeqCompact.subseq_of_frequently_in hY.frequently
  have hSub : Tendsto φ atTop atTop := hφ.tendsto_atTop
  let a' (j : ℕ) : MulAut (Deck R.val) := MulAut.conj (E.symm (d j)) * a j
  have ha' (j : ℕ) : GeometricMarkingChange P (a' j) :=
    geometricMarkingChange_mul P (geometricMarkingChange_conj P _) (ha j)
  have hConj (j : ℕ) (w : Deck R.val) :
      rho.val.2.hom (a' j w) = y j * (u j).val.2.hom w * (y j)⁻¹ := by
    have he : rho.val.2.hom (E.symm (d j)) = (d j : PSL2) :=
      congrArg Subtype.val (E.apply_symm_apply (d j))
    simp only [a',MulAut.mul_apply,MulAut.conj_apply,map_mul,map_inv,he,y,hc,mul_inv_rev]
    group
  have hAll (w : Deck R.val) :
      Tendsto (fun j => rho.val.2.hom (a' (φ j) w)) atTop
        (𝓝 (C * tau.val.2.hom w * C⁻¹)) := by
    have he := (hYlim.mul ((hEval w).comp hSub)).mul hYlim.inv
    exact he.congr' (.of_forall fun j => (hConj (φ j) w).symm)
  have hStable (w : Deck R.val) :
      ∀ᶠ j in atTop, rho.val.2.hom (a' (φ j) w) = C * tau.val.2.hom w * C⁻¹ := by
    have hClosed : IsClosed (Deck G : Set PSL2) := Subgroup.isClosed_of_discreteTopology
    have hMem : C * tau.val.2.hom w * C⁻¹ ∈ Deck G :=
      hClosed.mem_of_tendsto (hAll w) (.of_forall fun j => (E (a' (φ j) w)).property)
    let v : Deck G := ⟨C * tau.val.2.hom w * C⁻¹,hMem⟩
    have hFine : Tendsto (fun j => E (a' (φ j) w)) atTop (𝓝 v) :=
      tendsto_subtype_rng.mpr (hAll w)
    have hHere : ({v} : Set (Deck G)) ∈ 𝓝 v := (isOpen_discrete _).mem_nhds (by simp)
    exact (hFine.eventually hHere).mono fun j hj => congrArg Subtype.val (mem_singleton_iff.mp hj)
  have hSimul : ∀ᶠ j in atTop, ∀ w ∈ s,
      rho.val.2.hom (a' (φ j) w) = C * tau.val.2.hom w * C⁻¹ :=
    hFin.eventually_all.mpr (fun w _ => hStable w)
  obtain ⟨k,hk⟩ := hSimul.exists
  let one := rho.val.2.hom.comp (a' (φ k)).toMonoidHom
  let two := (MulAut.conj C).toMonoidHom.comp tau.val.2.hom
  have hEq : one = two := MonoidHom.eq_of_eqOn_dense hS hk
  refine ⟨tendsto_nhds_unique hLc hL,a' (φ k),ha' _,C,fun w => ?_⟩
  have he := congrArg (fun f : Deck R.val →* PSL2 => f w) hEq
  change rho.val.2.hom (a' (φ k) w) = C * tau.val.2.hom w * C⁻¹ at he
  rw [he]
  group

private theorem totalRepresentation_secondCountable :
    SecondCountableTopology (TotalRepresentation P Z) := by
  let : SecondCountableTopology (Representation R) :=
    (representation_polishSpace R).toSecondCountableTopology
  let : SecondCountableTopology (LengthFace n Z) := TopologicalSpace.Subtype.secondCountableTopology _
  change SecondCountableTopology
    {p : LengthFace n Z × Representation R // WP.V5.Local.BorderedWP.MixedAdmissible P p.1.val p.2}
  exact TopologicalSpace.Subtype.secondCountableTopology _

/-- Every original full geometric orbit, with its given individual
peripheral labels and its unchanged physical length vector, is closed. -/
theorem isClosed_totalMarkingOrbit (rho : TotalRepresentation P Z) :
    IsClosed {tau : TotalRepresentation P Z | TotalMarkingOrbit rho tau} := by
  let : SecondCountableTopology (TotalRepresentation P Z) :=
    totalRepresentation_secondCountable P Z
  apply isSeqClosed_iff_isClosed.mp
  intro u tau hu ht
  exact limits_of_fixed_total_marking_orbit P Z rho tau u hu ht

/-- The same original unmarked quotient is T1, since its point fibres are
the closed actual marked orbits. -/
theorem totalModuli_t1Space : T1Space (TotalModuli P Z) where
  t1 q := by
    induction q using Quot.ind with
    | _ rho =>
      apply isQuotientMap_quot_mk.isClosed_preimage.mp
      have he : (totalModuliProjection P Z) ⁻¹' {totalModuliProjection P Z rho} =
          {tau : TotalRepresentation P Z | TotalMarkingOrbit rho tau} := by
        ext tau
        simp only [mem_preimage,mem_singleton_iff,mem_ofPred_eq]
        rw [eq_comm,totalModuliProjection_eq_iff]
      rw [he]
      exact isClosed_totalMarkingOrbit P Z rho

/-- Countable separation in the original Borel sigma algebra of the
original full labelled unmarked quotient. -/
theorem actual_unmarked_fricke_countably_separated :
    @MeasurableSpace.CountablySeparated (TotalModuli P Z) (borel (TotalModuli P Z)) := by
  let : SecondCountableTopology (TotalRepresentation P Z) :=
    totalRepresentation_secondCountable P Z
  have hQ : IsOpenQuotientMap (totalModuliProjection P Z) :=
    .of_isOpenMap_isQuotientMap (isOpenMap_totalModuliProjection P Z) isQuotientMap_quot_mk
  let : SecondCountableTopology (TotalModuli P Z) := hQ.secondCountableTopology
  let : T1Space (TotalModuli P Z) := totalModuli_t1Space P Z
  infer_instance

end WP.V5.Local.BorderedSource
