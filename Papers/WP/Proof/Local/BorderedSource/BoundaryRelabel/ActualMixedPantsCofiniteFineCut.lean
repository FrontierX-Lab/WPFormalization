import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOriginalMixedDoubleCompletion
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMixedCofiniteWaistRefinement
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus

/-! The true original full pants cut is realized on the same cofinite
parent as the exact mixed marked convex core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.CosetUnfolding
open WP.V5.ActualCutFibre WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut Axial ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet

/-- An entire original simple family in the open native chamber keeps
its periods, original primitive words and pairwise disjoint traces in
the cofinite parent. -/
theorem actual_simple_chamber_axes_embed_in_parent
    (Γ : SurfaceGroup) {m d : ℕ} (A : Fin m → PSLAxis Γ) (c : Vertex Γ A)
    (B : Fin d → PSLAxis (componentSurface Γ A c))
    (hB : IsSimpleCut (componentSurface Γ A c) B)
    (hInside : ∀ i, range (B i).axis ⊆ componentRegion Γ A c) :
    ∃ C : Fin d → PSLAxis Γ, IsSimpleCut Γ C ∧
      ∀ i, (C i).axis = (B i).axis ∧ (C i).period = (B i).period ∧
        ((C i).deck : PSL2) = ((B i).deck : PSL2) := by
  let S := componentSurface Γ A c
  choose C hAxis hLen hDeck hSimple using fun i =>
    actual_simple_chamber_axis_embeds_in_parent Γ A c (B i) (hB.1 i) (hInside i)
  refine ⟨C,⟨hSimple,?_⟩,fun i => ⟨hAxis i,hLen i,hDeck i⟩⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
  rw [hAxis i] at hu
  rw [hAxis j] at hv
  obtain ⟨e,he⟩ := (projection_eq_iff Γ u v).mp he.symm
  have hMem := mem_componentStabilizer_of_point Γ A c e u (hInside i hu) (he.symm ▸ hInside j hv)
  let e' : Deck S := ⟨e.val,Subgroup.mem_map.mpr ⟨e,hMem,rfl⟩⟩
  have hEq : projection S u = projection S v := (projection_eq_iff S u v).mpr ⟨e',he⟩
  exact Set.disjoint_left.mp (hB.2 i j hij) (show projection S u ∈ pslAxisTrace S (B i) from
    ⟨u,hu,rfl⟩) (hEq.symm ▸ (show projection S v ∈ pslAxisTrace S (B j) from ⟨v,hv,rfl⟩))

/-- Two genuine simple families concatenate when the new axes stay in
the open old cut. This keeps the exact original order and each label. -/
theorem original_append_internal_simple_cut_family
    (Γ : SurfaceGroup) {m d : ℕ} (A : Fin m → PSLAxis Γ) (B : Fin d → PSLAxis Γ)
    (hA : IsSimpleCut Γ A) (hB : IsSimpleCut Γ B)
    (hInside : ∀ i, range (B i).axis ⊆ CutTree.cutOpen Γ A) :
    IsSimpleCut Γ (Fin.append A B) := by
  have hCross (i : Fin m) (j : Fin d) : Disjoint (pslAxisTrace Γ (A i)) (pslAxisTrace Γ (B j)) := by
    apply Set.disjoint_left.mpr
    rintro _ hp ⟨z,hz,rfl⟩
    exact hInside j hz (mem_iUnion.mpr ⟨i,hp⟩)
  refine ⟨fun i => ?_,fun i j => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using hA.1 i
    · simpa only [Fin.append_right] using hB.1 i
  · revert j
    refine Fin.addCases (fun i j => ?_) (fun i j => ?_) i
    · refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_) j
      · simpa only [Fin.append_left] using hA.2 i j (fun h => hj (congrArg (Fin.castAdd d) h))
      · simpa only [Fin.append_left,Fin.append_right] using hCross i j
    · refine Fin.addCases (fun j _ => ?_) (fun j hj => ?_) j
      · simpa only [Fin.append_left,Fin.append_right] using (hCross j i).symm
      · simpa only [Fin.append_right] using hB.2 i j (fun h => hj (congrArg (Fin.natAdd m) h))

private theorem cast_chamber_axis_readout {Γ S : SurfaceGroup} (he : Γ = S) (a : PSLAxis Γ) :
    let b : PSLAxis S := he ▸ a
    b.axis = a.axis ∧ b.period = a.period ∧ (b.deck : PSL2) = (a.deck : PSL2) := by
  cases he
  exact ⟨rfl,rfl,rfl⟩

private theorem cast_chamber_simple_cut {Γ S : SurfaceGroup} (he : Γ = S)
    {d : ℕ} (b : Fin d → PSLAxis Γ) (hb : IsSimpleCut Γ b) :
    IsSimpleCut S (fun i => he ▸ b i) := by
  cases he
  exact hb

set_option maxHeartbeats 1800000 in
-- The same mixed core is identified before transporting the full original tuple.
/-- On the genuine cofinite parent of an actual mixed point, the
whole given marked reference cut lies in the old chamber with exactly
its original holonomy words and periods. -/
theorem actual_original_mixed_pants_has_cofinite_fine_cut
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (D : ReferencePants R P g) (rho : BorderedWP.MarkedRepresentation P L)
    (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {m : ℕ} (κ : Fin m → Classes.Primitive l.group)
    (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
      (Ico 0 (Classes.length l.group (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group (orderedCut l.group κ))
    (hGroup : Deck (cutSurface Γ.val l (orderedCut l.group κ) z) =
      Deck (BorderedWP.markedImage rho)) :
    ∃ (A : Fin m → PSLAxis Γ.val) (c : Vertex Γ.val A)
      (B : Fin (pantsDimension g n) → PSLAxis Γ.val),
      prescribedNativeTuple Γ.val l A = κ ∧
      Deck (componentSurface Γ.val A c) = Deck (BorderedWP.markedImage rho) ∧
      IsSimpleCut Γ.val (Fin.append A B) ∧
      ∀ i, range (B i).axis ⊆ componentRegion Γ.val A c ∧
        ((B i).deck : PSL2) = rho.val.hom (D.axis i).deck ∧
        (B i).period = physicalLength (rho.val.hom (D.axis i).deck) := by
  let G := BorderedWP.markedImage rho
  let m₀ := surfaceLift R.val
  let m' := surfaceLift G
  let : DiscreteTopology m₀.group := lift_discrete (Deck R.val) m₀
  let : IsCancelSMul (Deck R.val) ℍ := native_free_of_torsionFree _ R.val.property.2
  let : IsCancelSMul m₀.group ℍ := lift_free (Deck R.val) m₀
  let : DiscreteTopology m'.group := lift_discrete (Deck G) m'
  let : IsCancelSMul (Deck G) ℍ := native_free_of_torsionFree _ G.property.2
  let : IsCancelSMul m'.group ℍ := lift_free (Deck G) m'
  obtain ⟨b,hb,hDeck⟩ := actual_marked_simple_cut_of_original_reference rho m₀ m' D.axis
    ⟨D.simple,D.disjoint⟩
  let F := orderedCut l.group κ
  obtain ⟨A,c,hA,hTuple,hClosure,hSurface⟩ :=
    native_cofinite_cut_surface_realizes_psl_component Γ l κ hs hd z hz
  let S := componentSurface Γ.val A c
  have hDeckS : Deck S = Deck G := (congrArg Deck hSurface).symm.trans hGroup
  have hId : G = S := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact congrArg SetLike.coe hDeckS.symm
  have hOldCore : pieceDomain l.group F z = CoreCover.coreDomain (Deck G) := by
    rw [native_cofinite_pieceDomain_eq_core Γ l κ hs hd z hz,hGroup]
  have hKlein : Convex ℝ (klein '' CoreCover.coreDomain (Deck G)) := by
    rw [← hOldCore]
    exact pieceDomain_klein_convex l.group F z
  have hIn (i) : range (b i).axis ⊆ interior (CoreCover.coreDomain (Deck G)) :=
    original_marked_reference_cuff_in_actual_core_interior_of_peripheral
      P rho m' hKlein (D.axis i) (b i) (hDeck i)
  let b' : Fin (pantsDimension g n) → PSLAxis S := fun i => hId ▸ b i
  have hb' : IsSimpleCut S b' := cast_chamber_simple_cut hId b hb
  have hRead (i) : (b' i).axis = (b i).axis ∧ (b' i).period = (b i).period ∧
      ((b' i).deck : PSL2) = ((b i).deck : PSL2) := cast_chamber_axis_readout hId (b i)
  have hInside (i) : range (b' i).axis ⊆ componentRegion Γ.val A c := by
    rw [(hRead i).1,← (Complement.Classical.cut_component_geometry Γ.val A hA c).2]
    change range (b i).axis ⊆ interior (closure (componentRegion Γ.val A c))
    rw [← hClosure,hOldCore]
    exact hIn i
  obtain ⟨B,hB,hBRead⟩ := actual_simple_chamber_axes_embed_in_parent Γ.val A c b' hb' hInside
  have hBIn (i) : range (B i).axis ⊆ componentRegion Γ.val A c := by
    rw [(hBRead i).1]
    exact hInside i
  refine ⟨A,c,B,hTuple,hDeckS,original_append_internal_simple_cut_family Γ.val A B hA hB
    (fun i z hz => (hBIn i hz).1),fun i => ⟨hBIn i,?_,?_⟩⟩
  · rw [(hBRead i).2.2,(hRead i).2.2,hDeck]
    rfl
  · have hPeriod : (B i).period =
        physicalLength ((B i).deck : PSL2) :=
      psl_period_eq_translationLength _ _ (B i).isometry _ (B i).period_pos (B i).translates
    rw [hPeriod,(hBRead i).2.2,(hRead i).2.2,hDeck]
    rfl

end WP.V5.BoundaryRelabelProposal
