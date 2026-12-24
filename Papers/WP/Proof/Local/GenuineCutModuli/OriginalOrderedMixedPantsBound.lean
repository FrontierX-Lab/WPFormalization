import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedTwoCuspPants
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalBoundedMulticurveRefinement
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalBoundedInheritedChamberCut
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMixedBoundedCutPullback
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSinglePieceCofiniteCompletion
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeCofiniteMixedCutCore
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionOriginalSlots

/-! The original positive-boundary marked chamber inherits a full
quantitatively bounded cut from its actual rooted cofinite completion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.CutTree
open WP.V5.GenuineChildCut WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge CompleteFiniteType FiniteCut MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)

private theorem deck_group_eq_surface {X Y : SurfaceGroup} (h : Deck X = Deck Y) :
    X = Y := by
  apply Subtype.ext
  apply congrArg SubgroupState.mk
  apply ClosedSubgroup.ext
  ext d
  change d ∈ Deck X ↔ d ∈ Deck Y
  rw [h]

private theorem pullback_of_same_chamber
    {g a k : ℕ} {st : Stable g (a + k)}
    (S : ClassicalWPTypeSource SB g (a + k) st)
    (L : PositiveLengths k)
    (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral
      (Fin.append (fun _ : Fin a => 0) L.val))
    (X : SurfaceGroup) (hX : X = BorderedWP.markedImage ρ)
    (l : SL2Lift (Deck X)) {r : ℕ} (b : Fin r → PSLAxis X) (hb : IsSimpleCut X b)
    (hB : ∀ i, range (b i).axis ⊆ interior (CoreCover.coreDomain (Deck X))) (bound : ℝ)
    (hLen : ∀ i, (b i).period ≤ bound) :
    ∃ c : Fin r → PSLAxis S.reference.val, IsSimpleCut S.reference.val c ∧
      ∀ i, physicalLength (ρ.val.hom (c i).deck) ≤ bound := by
  subst X
  obtain ⟨c,hc,hRead⟩ := original_mixed_bounded_cut_pulls_back S L ρ l b hb hB
  exact ⟨c,hc,fun i => (hRead i).trans_le (hLen i)⟩

set_option maxHeartbeats 2100000 in
-- The exact cofinite root and its fine physical trace use dependent chamber types.
/-- Every ordered mixed original physical slice with a positive boundary
has a uniform genuine pants-length bound in its original marked group. -/
theorem actual_ordered_mixed_uniform_pants_cut_native {g a k : ℕ} (st : Stable g (a + k))
    (hk : 0 < k) (L : PositiveLengths k)
    (ρ : BorderedWP.MarkedRepresentation (W.typeData g (a + k) st).referencePeripheral
      (Fin.append (fun _ : Fin a => 0) L.val)) :
    let S := W.typeData g (a + k) st
    let r := pantsDimension g (a + k)
    let m := pantsDimension g ((a + k)+k)
    let B := 2 * Real.pi * (2 * (g : ℝ) + ((a + k)+k : ℕ) - 2)
    ∃ c : Fin r → PSLAxis S.reference.val, IsSimpleCut S.reference.val c ∧
      ∀ i, physicalLength (ρ.val.hom (c i).deck) ≤ (8 : ℝ)^m * (B + ∑ i, L.val i) := by
  intro S r m B
  classical
  obtain ⟨Γ,l,hDisc,hFree,δ,hδi,hδs,hδd,hf,β,E,hL,z,hz,hZ,hDeck⟩ :=
    actual_single_mixed_piece_cofinite_completion_rooted_of_two_cusp_pants W st L ρ
      (hasMarkedTwoCuspPants_actual W)
  let : DiscreteTopology l.group := hDisc
  let : IsCancelSMul l.group ℍ := hFree
  let Δ := l.group
  let C := cutData Δ δ hδi hδs hδd hf β
  let K := orderedCut Δ δ
  let v := componentEquiv Δ δ hδi hδs hδd hf β (factoryVertex Δ K z hz)
  have hv : v = E.vertexEquiv (Fin.castAdd k 0) := hZ
  have hCg : C.genus v = g := by
    rw [hv,E.genus_eq]
    rfl
  have hCn : C.boundaryCount v = a+k := by
    rw [hv,← E.boundaryCount_eq,completion_original_boundaryCount]
    simp [MulticurveCutData.boundaryCount,MulticurveCutData.Boundary]
  have hSt : Stable (C.genus v) (C.boundaryCount v) := by rwa [hCg,hCn]
  have hComponents : C.components = 1+k := by
    have h : Fintype.card (Fin C.components) = Fintype.card (Fin (1+k)) :=
      (Fintype.card_congr E.vertexEquiv).symm
    simpa only [Fintype.card_fin] using h
  have hGenusSum : (∑ j : Fin C.components, C.genus j) = g := by
    have hRow (j : Fin (1+k)) : C.genus (E.vertexEquiv j) =
        Fin.addCases (fun _ : Fin 1 => g) (fun _ : Fin k => 0) j := E.genus_eq j
    have hSum := (E.vertexEquiv.sum_comp C.genus).symm
    change (∑ j : Fin C.components, C.genus j) =
      ∑ j : Fin (1+k), C.genus (E.vertexEquiv j) at hSum
    rw [hSum]
    simp_rw [hRow]
    rw [Fin.sum_univ_add]
    simp
  let Q := completeBorderedGeometry Δ hf
  have hEuler := cut_euler Δ δ hδi hδs hδd hf β
  change (∑ j : Fin C.components, C.genus j) + (0+k) + 1 = Q.genus + C.components at hEuler
  rw [hGenusSum,hComponents] at hEuler
  have hG : Q.genus = g := by omega
  have hQn : Q.cusps = (a + k)+k := by
    change Nat.card (ParabolicCuspClass Δ) = (a + k)+k
    have h := (Nat.card_congr β).symm.trans (Nat.card_fin (a+(k+k)))
    simpa only [Nat.add_assoc] using h
  have hA : (OrbitSurface.area Δ univ).toReal = B := by
    have hQb : Q.boundaries = 0 := completeBorderedGeometry_boundaries_zero Δ hf
    have hχ := Q.euler_eq
    rw [hG,hQb,hQn,add_zero] at hχ
    have hχ' : (Q.negativeEuler : ℝ) + 2 = 2*(g : ℝ) + ((a + k)+k : ℕ) := by exact_mod_cast hχ
    have h := congrArg ENNReal.toReal Q.gauss_bonnet
    change (OrbitSurface.area Δ univ).toReal =
      (ENNReal.ofReal (2 * Real.pi * (Q.negativeEuler : ℝ))).toReal at h
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    dsimp [B]
    rw [h]
    congr 1
    linarith only [hχ']
  have hCard : K.card = k := by
    change (Finset.univ.image δ).card = k
    rw [Finset.card_image_of_injective _ hδi,Finset.card_univ,Fintype.card_fin,Nat.zero_add]
  have hDim : K.card ≤ pantsDimension Q.genus (a+(k+k)) := by
    rw [hCard,hG]
    unfold Stable at st
    unfold pantsDimension
    omega
  let M := ∑ i, L.val i
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => (L.property i).le)
  have hBound (d : Classes.Primitive Δ) (hd : d ∈ K) : Classes.length Δ d ≤ M := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    let j := Fin.cast (Nat.zero_add k) i
    have hj : Fin.natAdd 0 j = i := by
      apply Fin.ext
      simp [j]
    rw [← hj,hL j]
    exact Finset.single_le_sum (fun d _ => (L.property d).le) (Finset.mem_univ j)
  obtain ⟨F,hKF,hF,hS,hD,hLen⟩ := exists_actual_bounded_pants_refinement Δ hf β K
    (Finset.card_pos.mp (hCard.symm ▸ hk)) (orderedCut_simple Δ δ hδs)
    (orderedCut_disjoint Δ δ hδd) M hBound hDim
  let e := F.equivFin.symm
  let κ : Fin F.card → Classes.Primitive Δ := fun i => (e i).val
  have hi : Injective κ := Subtype.val_injective.comp e.injective
  have hs (i) := hS (κ i) (e i).property
  have hd (i j) (h : i ≠ j) := hD (κ i) (e i).property (κ j) (e j).property (hi.ne h)
  let ι : Fin (0+k) ↪ Fin F.card :=
    ⟨fun i => e.symm ⟨δ i,hKF (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩,
      fun i j h => hδi (congrArg Subtype.val (e.symm.injective h))⟩
  have hι : κ ∘ ι = δ := by
    funext i
    change (e (e.symm ⟨δ i,_⟩)).val = δ i
    rw [e.apply_symm_apply]
  have hFine := actual_full_native_cut_trivalent Δ hf β κ hi hs hd hF
  let X := cutSurface Γ.val l K z
  have hX : X = BorderedWP.markedImage ρ := deck_group_eq_surface hDeck
  let bound := (8 : ℝ)^m * (B + M)
  have hLen' (i : Fin F.card) : Classes.length Δ (κ i) ≤ bound := by
    have h := hLen (κ i) (e i).property
    have hG' : (completeBorderedGeometry Δ hf).genus = g := hG
    simpa only [bound,m,hG',← Nat.add_assoc,hA,max_eq_right hM] using h
  obtain ⟨b,hb,hIn,hLengths⟩ := exists_original_bounded_chamber_pants_cut_of_tuple_eq
    Γ l hf β κ hi hs hd ι δ hι hδi hδs hδd hFine bound hLen' z hz hSt
  have hRank : pantsDimension (C.genus v) (C.boundaryCount v) = r := by rw [hCg,hCn]
  let a' : Fin r → PSLAxis X := b ∘ (finCongr hRank).symm
  have ha' : IsSimpleCut X a' := ⟨fun i => hb.1 _,fun i j h =>
    hb.2 _ _ ((finCongr hRank).symm.injective.ne h)⟩
  have hCore := native_cofinite_pieceDomain_eq_core Γ l δ hδs hδd z hz
  have hInside (i : Fin r) : range (a' i).axis ⊆ interior (CoreCover.coreDomain (Deck X)) := by
    rw [← hCore,pieceDomain_interior_eq_component Δ K z hz]
    exact hIn _
  exact pullback_of_same_chamber S L ρ X hX (cutLift Γ.val l K z) a' ha' hInside
    bound (fun i => hLengths ((finCongr hRank).symm i))

include J in
/-- Every ordered mixed original physical slice with a positive boundary
has a uniform genuine pants-length bound in its original marked group. -/
theorem actual_ordered_mixed_uniform_pants_cut {g a k : ℕ} (st : Stable g (a + k))
    (hk : 0 < k) (L : PositiveLengths k)
    (ρ : BorderedWP.MarkedRepresentation (W.typeData g (a + k) st).referencePeripheral
      (Fin.append (fun _ : Fin a => 0) L.val)) :
    let S := W.typeData g (a + k) st
    let r := pantsDimension g (a + k)
    let m := pantsDimension g ((a + k)+k)
    let B := 2 * Real.pi * (2 * (g : ℝ) + ((a + k)+k : ℕ) - 2)
    ∃ c : Fin r → PSLAxis S.reference.val, IsSimpleCut S.reference.val c ∧
      ∀ i, physicalLength (ρ.val.hom (c i).deck) ≤ (8 : ℝ)^m * (B + ∑ i, L.val i) :=
  actual_ordered_mixed_uniform_pants_cut_native W st hk L ρ

end WP.V5.BoundaryRelabelProposal
