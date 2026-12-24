import Vendor.SurfaceClassification.FiniteCyclicDerivedRewrites
import Vendor.SurfaceClassification.FiniteCyclicSphereRealization
import Papers.WP.Proof.Geometry.FiniteSideMatchingRealization
import Vendor.SurfaceClassification.FiniteCyclicWordReductionCore
import Papers.WP.Proof.Local.ConformalWitness.ModelDictionaryCandidate.PlanarBoundaryCollapse
import Papers.WP.Proof.Topology.StandardModelHalfAtlas

noncomputable section PlanarCappingPairedWord

/-! The orientable polygon obtained by pinching the free sides of the
literal handle-free word is a sphere, by the verified adjacent inverse
pair moves. The order of the edge names follows the remaining blocks. -/

set_option autoImplicit false

namespace WP.Topology.StandardOrientable

open LeanEval.Topology.ClassificationOfSurfaces
open SurfaceCellComplex FiniteCyclicPresentation

def planarCappingWord : (b : ℕ) → List (SignedDart (Fin b))
  | 0 => []
  | b + 1 => [.pos (P1.freshEdge b), .neg (P1.freshEdge b)] ++
      P2.retainWord (planarCappingWord b)

theorem planarCappingWord_length (b : ℕ) : (planarCappingWord b).length = 2 * b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [planarCappingWord, List.length_cons, List.length_nil, List.length_append,
      P2.retainWord, List.length_map, ih]
    omega

/-- The two retained positions of each actual handle-free block carry
opposite darts of one edge, in their original order. -/
theorem planarCappingWord_get_block (b : ℕ) (j : Fin b) (k : Fin 2) :
    (planarCappingWord b)[j.val * 2 + k.val]'(by
      rw [planarCappingWord_length]
      have hj := j.isLt
      have hk := k.isLt
      omega) = if k = 0 then .pos j.rev else .neg j.rev := by
  induction b with
  | zero => exact Fin.elim0 j
  | succ b ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · fin_cases k <;> simp [planarCappingWord, P1.freshEdge]
    · have hIndex : i.succ.val * 2 + k.val - 2 = i.val * 2 + k.val := by
        simp only [Fin.val_succ]
        omega
      have hRev : i.succ.rev = (i.rev).castSucc := by
        apply Fin.ext
        simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
        omega
      let first := [SignedDart.pos (P1.freshEdge b), SignedDart.neg (P1.freshEdge b)]
      let rest := P2.retainWord (planarCappingWord b)
      have hbound : i.succ.val * 2 + k.val < (first ++ rest).length := by
        change i.succ.val * 2 + k.val < (planarCappingWord (b + 1)).length
        rw [planarCappingWord_length]
        have hi := i.isLt
        have hk := k.isLt
        omega
      have hge : first.length ≤ i.succ.val * 2 + k.val := by
        change 2 ≤ i.succ.val * 2 + k.val
        simp only [Fin.val_succ]
        omega
      change (first ++ rest)[i.succ.val * 2 + k.val]'hbound = _
      rw [List.getElem_append_right hge]
      have hRest : i.succ.val * 2 + k.val - 2 < (P2.retainWord (planarCappingWord b)).length := by
        rw [hIndex]
        simp only [P2.retainWord, List.length_map, planarCappingWord_length]
        have hi := i.isLt
        have hk := k.isLt
        omega
      change (P2.retainWord (planarCappingWord b))[i.succ.val * 2 + k.val - 2]'hRest = _
      have hiBound : i.val * 2 + k.val < (planarCappingWord b).length := by
        rw [planarCappingWord_length]
        have hi := i.isLt
        have hk := k.isLt
        omega
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hRest, hIndex, P2.retainWord,
        List.getElem?_map, List.getElem?_eq_getElem hiBound, ih, hRev]
      split_ifs <;> rfl

private theorem planarCappingWord_ne_nil {b : ℕ} (hb : 0 < b) : planarCappingWord b ≠ [] := by
  intro he
  have h := planarCappingWord_length b
  rw [he, List.length_nil] at h
  omega

private theorem retainWord_fresh_count (b : ℕ) (w : List (SignedDart (Fin b))) :
    ((P2.retainWord w).map edgeOfDart).count (P1.freshEdge b) = 0 := by
  apply List.count_eq_zero.mpr
  intro h
  obtain ⟨x, hx, he⟩ := List.mem_map.mp h
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
  exact P1.firstSubedge_ne_freshEdge (edgeOfDart d) (by
    simpa only [P1.edgeOfDart_castSuccDart, P1.firstSubedge] using he)

private theorem planarCappingWord_count (b : ℕ) (i : Fin b) :
    ((planarCappingWord b).map edgeOfDart).count i = 2 := by
  induction b with
  | zero => exact Fin.elim0 i
  | succ b ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change ((planarCappingWord (b+1)).map edgeOfDart).count (P1.freshEdge b) = 2
      simp [planarCappingWord, List.count_cons, retainWord_fresh_count]
    · have hne : P1.freshEdge b ≠ j.castSucc := (P1.firstSubedge_ne_freshEdge j).symm
      simp only [planarCappingWord, List.cons_append, List.nil_append, List.map_cons,
        edgeOfDart, List.count_cons, beq_iff_eq, hne, Ne.symm hne, if_false, add_zero, zero_add,
        P2.count_retainWord_castSucc, ih]

theorem planarCappingWord_valid (b : ℕ) (hb : 0 < b) :
    (Dyck.oneFace (planarCappingWord b)).IsSurfaceValid := by
  refine ⟨⟨0⟩, ?_, ?_, ?_⟩
  · intro f
    rw [Dyck.oneFace_face_eq_zero (planarCappingWord b) f, Dyck.oneFace_boundary_zero]
    exact planarCappingWord_ne_nil hb
  · intro f g _
    rw [Dyck.oneFace_face_eq_zero (planarCappingWord b) f,
      Dyck.oneFace_face_eq_zero (planarCappingWord b) g]
  · intro i
    exact Or.inr ((Dyck.oneFace_edgeMultiplicity _ i).trans (planarCappingWord_count b i))

private theorem normalize_planarCappingWord (n : ℕ)
    (valid : (Dyck.oneFace (planarCappingWord (n+1))).IsSurfaceValid) :
    NormalizationEquivalent ⟨Dyck.oneFace (planarCappingWord (n+1)), valid⟩
      ⟨twoMonogonSphere, twoMonogonSphere_isSurfaceValid⟩ := by
  induction n with
  | zero => exact Cancellation.sphereNormalizationEquivalent valid
  | succ n ih =>
    let w := planarCappingWord (n+1)
    have hw : w ≠ [] := planarCappingWord_ne_nil (Nat.succ_pos _)
    have hs : (Cancellation.source w).IsSurfaceValid := valid
    exact (Cancellation.normalizationEquivalent w hw hs).trans
      (ih (Cancellation.target_isSurfaceValid w hw hs))

/-- The fully paired word left by the boundary pinch has the literal
verified sphere as its realization. -/
def planarCappingWordSphere (b : ℕ) (hb : 0 < b) :
    (Dyck.oneFace (planarCappingWord b)).PolygonalRealization
      (planarCappingWord_valid b hb) ≃ₜ SphereRepresentative := by
  cases b with
  | zero => omega
  | succ n =>
    let hom := Classical.choice (normalize_planarCappingWord n
      (planarCappingWord_valid (n + 1) hb)).polygonallyEquivalent
    exact hom.trans twoMonogonSphereRepresentativeHomeomorph

end WP.Topology.StandardOrientable

end PlanarCappingPairedWord

noncomputable section PlanarCappingMatching

/-! Side matching on the remaining two positions of each literal
genus-zero block, with its exact closed sphere realization. -/

set_option autoImplicit false

namespace WP.Topology.StandardOrientable

open LeanEval.Topology.ClassificationOfSurfaces
open SurfaceCellComplex FiniteCyclicPresentation
open WP.Topology.PartialMatchingClassification

def planarCappingSlots (b : ℕ) : Fin b × Fin 2 ≃ Fin (2 * b) where
  toFun s := ⟨s.1.val * 2 + s.2.val, by
    have h₁ := s.1.isLt
    have h₂ := s.2.isLt
    omega⟩
  invFun i :=
    (⟨i.val / 2, by have hi := i.isLt; omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
  left_inv s := by
    apply Prod.ext <;> apply Fin.ext
    · change (s.1.val * 2 + s.2.val) / 2 = s.1.val
      have h := s.2.isLt
      omega
    · change (s.1.val * 2 + s.2.val) % 2 = s.2.val
      have h := s.2.isLt
      omega
  right_inv i := by
    apply Fin.ext
    change (i.val / 2) * 2 + i.val % 2 = i.val
    omega

private def planarCappingMate (b : ℕ) (i : Fin (2 * b)) : Fin (2 * b) :=
  let s := (planarCappingSlots b).symm i
  planarCappingSlots b (s.1, s.2.rev)

private theorem planarCappingMate_slot (b : ℕ) (j : Fin b) (k : Fin 2) :
    planarCappingMate b (planarCappingSlots b (j, k)) = planarCappingSlots b (j, k.rev) := by
  rw [planarCappingMate, Equiv.symm_apply_apply]

private theorem planarCappingMate_involutive (b : ℕ) : Function.Involutive (planarCappingMate b) := by
  intro i
  obtain ⟨⟨j, k⟩, rfl⟩ := (planarCappingSlots b).surjective i
  simp only [planarCappingMate_slot, Fin.rev_rev]

/-- The two retained sides in one block are the unique opposite mates. -/
def planarCappingMatching (b : ℕ) : FiniteSideMatching (2 * b) where
  mate := (planarCappingMate_involutive b).toPerm (planarCappingMate b)
  involutive := planarCappingMate_involutive b

theorem planarCappingMatching_mate (b : ℕ) (j : Fin b) (k : Fin 2) :
    (planarCappingMatching b).mate (planarCappingSlots b (j, k)) =
      planarCappingSlots b (j, k.rev) :=
  planarCappingMate_slot b j k

private def planarCappingEdge (b : ℕ) (j : Fin b) : (planarCappingMatching b).Edge :=
  ⟨planarCappingSlots b (j, 0), by
    rw [planarCappingMatching_mate b j 0]
    change j.val * 2 + 0 ≤ j.val * 2 + 1
    omega⟩

private def planarCappingEdgeEquiv (b : ℕ) : Fin b ≃ (planarCappingMatching b).Edge :=
  Equiv.ofBijective (planarCappingEdge b) (by
    constructor
    · intro j k h
      exact congrArg Prod.fst ((planarCappingSlots b).injective (congrArg Subtype.val h))
    · intro e
      obtain ⟨⟨j, k⟩, hk⟩ := (planarCappingSlots b).surjective e.val
      fin_cases k
      · exact ⟨j, Subtype.ext hk⟩
      · have h := e.property
        rw [← hk, planarCappingMatching_mate] at h
        change j.val * 2 + 1 ≤ j.val * 2 + 0 at h
        omega)

private theorem planarCappingMatching_dart (b : ℕ) (j : Fin b) (k : Fin 2) :
    (planarCappingMatching b).dart (planarCappingSlots b (j, k)) =
      if k = 0 then .pos (planarCappingEdge b j) else .neg (planarCappingEdge b j) := by
  let M := planarCappingMatching b
  have h₀ : M.edge (planarCappingSlots b (j, 0)) = planarCappingEdge b j :=
    M.edge_representative (planarCappingEdge b j)
  have h₁ : M.edge (planarCappingSlots b (j, 1)) = planarCappingEdge b j := by
    have h := M.edge_mate (planarCappingSlots b (j, 0))
    rw [planarCappingMatching_mate] at h
    exact h.trans h₀
  fin_cases k
  · have hle : planarCappingSlots b (j, 0) ≤ M.mate (planarCappingSlots b (j, 0)) :=
      (planarCappingEdge b j).property
    change M.dart (planarCappingSlots b (j, 0)) = .pos (planarCappingEdge b j)
    simp only [FiniteSideMatching.dart, if_pos hle, h₀]
  · have hle : ¬ planarCappingSlots b (j, 1) ≤ M.mate (planarCappingSlots b (j, 1)) := by
      rw [planarCappingMatching_mate]
      change ¬ j.val * 2 + 1 ≤ j.val * 2 + 0
      omega
    change M.dart (planarCappingSlots b (j, 1)) = .neg (planarCappingEdge b j)
    simp only [FiniteSideMatching.dart, if_neg hle, h₁]

private theorem planarCappingMatching_word (b : ℕ) :
    (planarCappingWord b).map (SignedDart.mapEquiv
      (Fin.revPerm.trans (planarCappingEdgeEquiv b))) = (planarCappingMatching b).word := by
  let M := planarCappingMatching b
  apply List.ext_getElem
  · rw [List.length_map, planarCappingWord_length, M.word_length]
  · intro n hn hm
    have hnb : n < 2 * b := by
      simpa only [(planarCappingMatching b).word_length] using hm
    obtain ⟨⟨j, k⟩, he⟩ := (planarCappingSlots b).surjective ⟨n, hnb⟩
    have hv : n = j.val * 2 + k.val := (congrArg Fin.val he).symm
    subst n
    rw [List.getElem_map, planarCappingWord_get_block]
    have hget : M.word[j.val * 2 + k.val]'hm = M.dart (planarCappingSlots b (j, k)) := by
      exact List.getElem_ofFn ..
    change _ = M.word[j.val * 2 + k.val]'hm
    rw [hget, show M.dart (planarCappingSlots b (j, k)) =
      (planarCappingMatching b).dart (planarCappingSlots b (j, k)) from rfl, planarCappingMatching_dart]
    fin_cases k <;> simp [Fin.revPerm, planarCappingEdgeEquiv] <;> rfl

/-- The literal disk quotient by the remaining matching is the proved
standard sphere. The equivalence preserves the original paired relation. -/
def planarCappingMatchingSphere (b : ℕ) (hb : 0 < b) :
    Quot (planarCappingMatching b).relation ≃ₜ SphereRepresentative := by
  let M := planarCappingMatching b
  have hMb : 0 < 2 * b := by omega
  let iso := WordReduction.oneFaceSignedIsoToOfOneFaceWord
    (planarCappingWord b) M.word (Fin.revPerm.trans (planarCappingEdgeEquiv b))
    ((planarCappingMatching_word b).symm ▸ List.IsRotated.refl _)
  have hIso : NormalizationEquivalent
      ⟨Dyck.oneFace (planarCappingWord b), planarCappingWord_valid b hb⟩
      ⟨M.presentation, M.presentation_valid hMb⟩ :=
    NormalizationEquivalent.ofSignedIso iso
  exact (M.presentationRealizationHomeomorph hMb).symm.trans
    ((Classical.choice hIso.polygonallyEquivalent).symm.trans (planarCappingWordSphere b hb))

end WP.Topology.StandardOrientable

end PlanarCappingMatching

noncomputable section PlanarCappingMap

/-! The capping of the original handle-free quotient pinches exactly its
original physical boundary circles. -/

set_option autoImplicit false

open Set Metric _root_.Topology
open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.PartialMatchingClassification
open WP.Topology.CanonicalOrientableBoundary
open WP.Topology.CanonicalOrientableBoundary.UniformMatching

namespace WP.Topology.StandardOrientable

private theorem planarCorner_blocks (b : ℕ) (v : Corner 0 b) :
    ∃ (j : Fin b) (k : Fin 3), v = B 0 b j k := by
  rcases corner_decomposition 0 b v with ⟨i, _, _⟩ | ⟨j, k, h⟩
  · exact Fin.elim0 i
  · exact ⟨j, k, h⟩

private theorem planarCapping_mate_ne (b : ℕ) (v : Fin (2 * b)) :
    (planarCappingMatching b).mate v ≠ v := by
  obtain ⟨⟨j, k⟩, rfl⟩ := (planarCappingSlots b).surjective v
  rw [planarCappingMatching_mate]
  intro h
  have h' := congrArg Prod.snd ((planarCappingSlots b).injective h)
  fin_cases k <;> nomatch h'

private theorem diskMap_original_planarArc (b : ℕ) (hb : 0 < b)
    (j : Fin b) (k : Fin 3) (t : unitInterval) :
    (planarFreeSideCollapse b hb).diskMap ((matching 0 b).arc (B 0 b j k) t) =
      if k = 0 then (planarCappingMatching b).arc (planarCappingSlots b (j, 0)) t
      else (planarCappingMatching b).arc (planarCappingSlots b (j, 1))
        (if k = 1 then 0 else t) := by
  have hangle : ((matching 0 b).arc (B 0 b j k) t) =
      Complex.ClosedUnitDisc.bdyPtOfReal (planarBoundaryBlockParameter b hb j k t).val := by
    unfold FiniteSideMatching.arc
    congr 1
    rw [orientableBoundaryPosition_val, orientableBoundaryWord_length]
    simp [planarBoundaryBlockParameter]
    push_cast
    ring
  rw [hangle, BoundaryCollapse.diskMap_bdyPtOfReal, planarFreeSideCollapse_block]
  fin_cases k <;> simp [FiniteSideMatching.arc, planarCappingSlots] <;>
    push_cast <;> ring

private def diskPlanarCapping (b : ℕ) (hb : 0 < b) (x : Complex.ClosedUnitDisc) :
    Quot (planarCappingMatching b).relation :=
  Quot.mk _ ((planarFreeSideCollapse b hb).diskMap x)

private theorem diskPlanarCapping_respects (b : ℕ) (hb : 0 < b)
    (x y : Complex.ClosedUnitDisc) (h : (matching 0 b).relation x y) :
    diskPlanarCapping b hb x = diskPlanarCapping b hb y := by
  obtain ⟨v, hv, t, rfl, rfl⟩ := h
  obtain ⟨j, k, rfl⟩ := planarCorner_blocks b v
  change mate 0 b (B 0 b j k) ≠ B 0 b j k at hv
  change diskPlanarCapping b hb ((matching 0 b).arc (B 0 b j k) t) =
    diskPlanarCapping b hb ((matching 0 b).arc (mate 0 b (B 0 b j k)) (unitInterval.symm t))
  rw [mate_B] at hv ⊢
  unfold diskPlanarCapping
  rw [diskMap_original_planarArc, diskMap_original_planarArc]
  fin_cases k
  · exact Quot.sound ⟨planarCappingSlots b (j, 0), planarCapping_mate_ne b _,
      t, rfl, by rw [planarCappingMatching_mate]; rfl⟩
  · exact False.elim (hv rfl)
  · exact Quot.sound ⟨planarCappingSlots b (j, 1), planarCapping_mate_ne b _,
      t, rfl, by rw [planarCappingMatching_mate]; rfl⟩

/-- The continuous collapse to the genuine sphere, on the original
quotient with every original free boundary side. -/
def planarCapping (b : ℕ) (hb : 0 < b) : Quot (OrientableRel 0 b) → SphereRepresentative :=
  planarCappingMatchingSphere b hb ∘
    (Quot.lift (diskPlanarCapping b hb) (diskPlanarCapping_respects b hb) ∘
      (matchingBenchmarkHomeomorph 0 b).symm)

theorem continuous_planarCapping (b : ℕ) (hb : 0 < b) : Continuous (planarCapping b hb) := by
  apply (planarCappingMatchingSphere b hb).continuous.comp
  apply Continuous.comp _ (matchingBenchmarkHomeomorph 0 b).symm.continuous
  exact continuous_quot_lift (diskPlanarCapping_respects b hb)
    (continuous_quot_mk.comp (BoundaryCollapse.continuous_diskMap _))

theorem surjective_planarCapping (b : ℕ) (hb : 0 < b) :
    Function.Surjective (planarCapping b hb) := by
  apply (planarCappingMatchingSphere b hb).surjective.comp
  apply Function.Surjective.comp _ (matchingBenchmarkHomeomorph 0 b).symm.surjective
  intro z
  obtain ⟨x, rfl⟩ := Quot.exists_rep z
  obtain ⟨y, hy⟩ := BoundaryCollapse.diskMap_surjective (planarFreeSideCollapse b hb) x
  exact ⟨Quot.mk _ y, congrArg (Quot.mk _) hy⟩

private def planarCappingCornerLabel (b : ℕ) (v : Fin (2 * b)) : Option (Fin b) :=
  let jk := (planarCappingSlots b).symm v
  if jk.2 = 0 then none else some jk.1

private theorem planarCappingCornerLabel_slot (b : ℕ) (j : Fin b) (k : Fin 2) :
    planarCappingCornerLabel b (planarCappingSlots b (j, k)) = if k = 0 then none else some j := by
  rw [planarCappingCornerLabel, Equiv.symm_apply_apply]

private theorem planarCapping_next_odd (b : ℕ) (j : Fin b) :
    ∃ i : Fin b, finRotate (2 * b) (planarCappingSlots b (j, 1)) = planarCappingSlots b (i, 0) := by
  by_cases hj : j.val + 1 < b
  · refine ⟨⟨j.val + 1, hj⟩, Fin.ext ?_⟩
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    change (j.val * 2 + 1 + 1) % (2 * b) = (j.val + 1) * 2 + 0
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    refine ⟨⟨0, hb⟩, Fin.ext ?_⟩
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    change (j.val * 2 + 1 + 1) % (2 * b) = 0
    rw [show j.val * 2 + 1 + 1 = 2 * b by omega, Nat.mod_self]

private theorem planarCapping_next_even (b : ℕ) (j : Fin b) :
    finRotate (2 * b) (planarCappingSlots b (j, 0)) = planarCappingSlots b (j, 1) := by
  apply Fin.ext
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  change (j.val * 2 + 0 + 1) % (2 * b) = j.val * 2 + 1
  have := j.isLt
  rw [Nat.mod_eq_of_lt (by omega), add_zero]

private theorem planarCappingCornerLabel_eq_of_fiber (b : ℕ) (hb : 0 < b) (i j : Fin (2 * b))
    (h : Quot.mk (planarCappingMatching b).relation ((planarCappingMatching b).arc i 0) =
      Quot.mk _ ((planarCappingMatching b).arc j 0)) :
    planarCappingCornerLabel b i = planarCappingCornerLabel b j := by
  have he := (eqvGen_vertices_iff (planarCappingMatching b) (by omega) i j).mp
    (Quot.eqvGen_exact h)
  clear h
  induction he with
  | rel k l ht =>
    rcases ht with ⟨_, rfl⟩
    obtain ⟨⟨q, s⟩, rfl⟩ := (planarCappingSlots b).surjective k
    rw [planarCappingMatching_mate]
    fin_cases s
    · obtain ⟨i, hi⟩ := planarCapping_next_odd b q
      change planarCappingCornerLabel b (planarCappingSlots b (q, 0)) =
        planarCappingCornerLabel b (finRotate (2 * b) (planarCappingSlots b (q, 1)))
      rw [hi]
      simp [planarCappingCornerLabel_slot]
    · change planarCappingCornerLabel b (planarCappingSlots b (q, 1)) =
        planarCappingCornerLabel b (finRotate (2 * b) (planarCappingSlots b (q, 0)))
      rw [planarCapping_next_even]
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

private def planarRetainedSlot (k : Fin 2) : Fin 3 :=
  ⟨2 * k.val, by have := k.isLt; omega⟩

private theorem planarRetained_mate (b : ℕ) (j : Fin b) (k : Fin 2) :
    mate 0 b (B 0 b j (planarRetainedSlot k)) = B 0 b j (planarRetainedSlot k.rev) := by
  rw [mate_B]
  fin_cases k <;> rfl

private theorem planarRetained_ne_mate (b : ℕ) (j : Fin b) (k : Fin 2) :
    mate 0 b (B 0 b j (planarRetainedSlot k)) ≠ B 0 b j (planarRetainedSlot k) := by
  rw [planarRetained_mate]
  intro h
  have h' := congrArg Fin.val h
  simp only [orientableBoundaryPosition_val] at h'
  change 4 * 0 + j.val * 3 + 2 * k.rev.val = 4 * 0 + j.val * 3 + 2 * k.val at h'
  fin_cases k
  · change 0 + j.val * 3 + 2 = 0 + j.val * 3 + 0 at h'
    omega
  · change 0 + j.val * 3 + 0 = 0 + j.val * 3 + 2 at h'
    omega

private def capDisk (b : ℕ) (hb : 0 < b) := (planarFreeSideCollapse b hb).diskMap

private theorem capDisk_retained (b : ℕ) (hb : 0 < b)
    (j : Fin b) (k : Fin 2) (t : unitInterval) :
    capDisk b hb ((matching 0 b).arc (B 0 b j (planarRetainedSlot k)) t) =
      (planarCappingMatching b).arc (planarCappingSlots b (j, k)) t := by
  unfold capDisk
  rw [diskMap_original_planarArc]
  fin_cases k <;> rfl

private theorem capDisk_free (b : ℕ) (hb : 0 < b) (j : Fin b) (s : unitInterval) :
    capDisk b hb ((matching 0 b).arc (B 0 b j 1) s) =
      (planarCappingMatching b).arc (planarCappingSlots b (j, 1)) 0 := by
  unfold capDisk
  rw [diskMap_original_planarArc]
  rfl

private theorem capDisk_central (b : ℕ) (hb : 0 < b) (j : Fin b) :
    capDisk b hb ((matching 0 b).arc (B 0 b j 0) 0) =
      (planarCappingMatching b).arc (planarCappingSlots b (j, 0)) 0 := by
  unfold capDisk
  rw [diskMap_original_planarArc]
  rfl

private theorem planarOriginal_boundary_cases (b : ℕ) (hb : 0 < b)
    (z : Complex.ClosedUnitDisc) (hz : ‖z.val‖ = 1) :
    (∃ j : Fin b, z = (matching 0 b).arc (B 0 b j 0) 0) ∨
      (∃ (j : Fin b) (t : unitInterval), z = (matching 0 b).arc (B 0 b j 1) t) ∨
      (∃ (j : Fin b) (k : Fin 2) (t : unitInterval), t ≠ 0 ∧ t ≠ 1 ∧
        z = (matching 0 b).arc (B 0 b j (planarRetainedSlot k)) t) := by
  let hv : 1 ≤ 0 ∨ 1 ≤ b := Or.inr hb
  obtain ⟨v, t, rfl⟩ := exists_stock_arc_of_norm_one 0 b hv z hz
  obtain ⟨j, k, rfl⟩ := planarCorner_blocks b v
  fin_cases k
  · by_cases h₀ : t = 0
    · exact Or.inl ⟨j, by subst t; rfl⟩
    · by_cases h₁ : t = 1
      · subst t
        exact Or.inr (Or.inl ⟨j, 0, by
          change (matching 0 b).arc (B 0 b j 0) 1 = (matching 0 b).arc (B 0 b j 1) 0
          rw [arc_join, ← next_eq_finRotate]
          exact congrArg (fun v => (matching 0 b).arc v 0) (next_B_inner 0 b j (0 : Fin 2))⟩)
      · exact Or.inr (Or.inr ⟨j, 0, t, h₀, h₁, rfl⟩)
  · exact Or.inr (Or.inl ⟨j, t, rfl⟩)
  · by_cases h₀ : t = 0
    · subst t
      exact Or.inr (Or.inl ⟨j, 1, by
        change (matching 0 b).arc (B 0 b j 2) 0 = (matching 0 b).arc (B 0 b j 1) 1
        rw [arc_join, ← next_eq_finRotate]
        exact (congrArg (fun v => (matching 0 b).arc v 0) (next_B_inner 0 b j (1 : Fin 2))).symm⟩)
    · by_cases h₁ : t = 1
      · subst t
        left
        rw [arc_join, ← next_eq_finRotate]
        by_cases hj : j.val + 1 < b
        · exact ⟨⟨j.val + 1, hj⟩,
            congrArg (fun v => (matching 0 b).arc v 0) (next_B_step 0 b j ⟨j.val + 1, hj⟩ rfl)⟩
        · have hj' : j.val + 1 = b := by have := j.isLt; omega
          exact ⟨⟨0, hb⟩, congrArg (fun v => (matching 0 b).arc v 0) (next_B_wrap 0 b hv j hj')⟩
      · exact Or.inr (Or.inr ⟨j, 1, t, h₀, h₁, rfl⟩)

private theorem cappingArc_norm (b : ℕ) (i : Fin (2 * b)) (t : unitInterval) :
    ‖((planarCappingMatching b).arc i t).val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp
    (((i.val : ℝ) + t.val) / (2 * b : ℕ)).fourierChar.property

private theorem cappingArc_raw_interior (b : ℕ) (hb : 0 < b)
    (i j : Fin (2 * b)) (s t : unitInterval) (s0 : s ≠ 0) (s1 : s ≠ 1)
    (h : (planarCappingMatching b).arc i s = (planarCappingMatching b).arc j t) :
    i = j ∧ s = t := by
  rcases (arc_eq_iff (planarCappingMatching b) (by omega) i j s t).mp h with
    h | ⟨h, _, _⟩ | ⟨h, _, _⟩
  · exact h
  · exact False.elim (s1 h)
  · exact False.elim (s0 h)

private theorem cappingArc_interior_fiber (b : ℕ) (hb : 0 < b)
    (i j : Fin (2 * b)) (s t : unitInterval) (s0 : s ≠ 0) (s1 : s ≠ 1)
    (h : Quot.mk (planarCappingMatching b).relation ((planarCappingMatching b).arc i s) =
      Quot.mk _ ((planarCappingMatching b).arc j t)) :
    (i = j ∧ s = t) ∨ (j = (planarCappingMatching b).mate i ∧ t = unitInterval.symm s) := by
  rcases (eqvGen_iff_normal (planarCappingMatching b) (by omega) _ _).mp
      (Quot.eqvGen_exact h) with h | ⟨k, _, r, hk, hj⟩ | ⟨k, _, _, hk, _⟩
  · exact Or.inl (cappingArc_raw_interior b hb i j s t s0 s1 h)
  · obtain ⟨rfl, rfl⟩ := cappingArc_raw_interior b hb i k s r s0 s1 hk
    obtain ⟨hs0, hs1⟩ := symm_off_endpoints s s0 s1
    obtain ⟨hi, hs⟩ := cappingArc_raw_interior b hb _ j _ t hs0 hs1 hj.symm
    exact Or.inr ⟨hi.symm, hs.symm⟩
  · exact False.elim (s0 (cappingArc_raw_interior b hb i k s 0 s0 s1 hk).2)

private theorem cappingArc_interior_ne_vertex (b : ℕ) (hb : 0 < b)
    (i j : Fin (2 * b)) (s : unitInterval) (s0 : s ≠ 0) (s1 : s ≠ 1) :
    Quot.mk (planarCappingMatching b).relation ((planarCappingMatching b).arc i s) ≠
      Quot.mk _ ((planarCappingMatching b).arc j 0) := by
  intro h
  rcases cappingArc_interior_fiber b hb i j s 0 s0 s1 h with ⟨_, h⟩ | ⟨_, h⟩
  · exact s0 h
  · exact (symm_off_endpoints s s0 s1).1 h.symm

private theorem cap_boundary_fiber (b : ℕ) (hb : 0 < b) (x y : Complex.ClosedUnitDisc)
    (hx : ‖x.val‖ = 1) (hy : ‖y.val‖ = 1)
    (hxInterior : Quot.mk (OrientableRel 0 b) x ∉ freeSideSet 0 b)
    (h : diskPlanarCapping b hb x = diskPlanarCapping b hb y) :
    Quot.mk (OrientableRel 0 b) x = Quot.mk (OrientableRel 0 b) y := by
  let hv : 1 ≤ 0 ∨ 1 ≤ b := Or.inr hb
  change Quot.mk (planarCappingMatching b).relation (capDisk b hb x) =
    Quot.mk _ (capDisk b hb y) at h
  rcases planarOriginal_boundary_cases b hb x hx with
    ⟨i, rfl⟩ | ⟨i, s, rfl⟩ | ⟨i, k, s, hs0, hs1, rfl⟩
  · rw [capDisk_central] at h
    rcases planarOriginal_boundary_cases b hb y hy with
      ⟨j, rfl⟩ | ⟨j, t, rfl⟩ | ⟨j, l, t, ht0, ht1, rfl⟩
    · exact (cornerPoint_eq_iff 0 b hv _ _).mpr (by simp only [label_B]; rfl)
    · rw [capDisk_free] at h
      have hn := planarCappingCornerLabel_eq_of_fiber b hb _ _ h
      simp [planarCappingCornerLabel_slot] at hn
    · rw [capDisk_retained] at h
      exact False.elim (cappingArc_interior_ne_vertex b hb _ _ t ht0 ht1 h.symm)
  · exact False.elim (hxInterior (mem_iUnion.mpr ⟨i, ⟨s, rfl⟩⟩))
  · rw [capDisk_retained] at h
    rcases planarOriginal_boundary_cases b hb y hy with
      ⟨j, rfl⟩ | ⟨j, t, rfl⟩ | ⟨j, l, t, ht0, ht1, rfl⟩
    · rw [capDisk_central] at h
      exact False.elim (cappingArc_interior_ne_vertex b hb _ _ s hs0 hs1 h)
    · rw [capDisk_free] at h
      exact False.elim (cappingArc_interior_ne_vertex b hb _ _ s hs0 hs1 h)
    · rw [capDisk_retained] at h
      rcases cappingArc_interior_fiber b hb _ _ s t hs0 hs1 h with ⟨hSlot, rfl⟩ | ⟨hSlot, rfl⟩
      · have hp := (planarCappingSlots b).injective hSlot
        obtain ⟨rfl, rfl⟩ : i = j ∧ k = l := Prod.mk.inj hp
        rfl
      · rw [planarCappingMatching_mate] at hSlot
        have hp := (planarCappingSlots b).injective hSlot
        obtain ⟨hji, hkl⟩ : j = i ∧ l = k.rev := Prod.mk.inj hp
        subst j
        subst l
        exact (stockQuotient_eq_iff_normal 0 b hv _ _).mpr (Or.inr (Or.inl
          ⟨B 0 b i (planarRetainedSlot k), planarRetained_ne_mate b i k, s,
            rfl, by
              change _ = (matching 0 b).arc (mate 0 b (B 0 b i (planarRetainedSlot k))) (unitInterval.symm s)
              rw [planarRetained_mate]⟩))

private theorem cap_quotient_fiber (b : ℕ) (hb : 0 < b) (x y : Quot (OrientableRel 0 b))
    (hx : x ∉ freeSideSet 0 b) (h : planarCapping b hb x = planarCapping b hb y) : x = y := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep x
  obtain ⟨y, rfl⟩ := Quot.exists_rep y
  have h' : diskPlanarCapping b hb x = diskPlanarCapping b hb y := by
    apply (planarCappingMatchingSphere b hb).injective
    simpa only [planarCapping, Function.comp_apply, ← matchingBenchmarkHomeomorph_mk,
      Homeomorph.symm_apply_apply, Quot.lift_mk] using h
  change Quot.mk (planarCappingMatching b).relation (capDisk b hb x) =
    Quot.mk _ (capDisk b hb y) at h'
  have hxDist : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
  have hyDist : ‖y.val‖ ≤ 1 := mem_closedBall_zero_iff.mp y.property
  rcases (eqvGen_iff_normal (planarCappingMatching b) (by omega) _ _).mp
    (Quot.eqvGen_exact h') with hn | ⟨i, _, t, hX, hY⟩ | ⟨i, j, _, hX, hY⟩
  · have hNorm : ‖x.val‖ = ‖y.val‖ := by
      simpa only [capDisk, BoundaryCollapse.norm_diskMap] using
        congrArg (fun z : Complex.ClosedUnitDisc => ‖z.val‖) hn
    by_cases hx' : ‖x.val‖ = 1
    · exact cap_boundary_fiber b hb x y hx' (hNorm.symm.trans hx') hx h'
    · exact congrArg (Quot.mk (OrientableRel 0 b))
        (BoundaryCollapse.diskMap_injOn_interior _ (lt_of_le_of_ne hxDist hx')
          (lt_of_le_of_ne hyDist (hNorm ▸ hx')) hn)
  · have hx' : ‖x.val‖ = 1 := by
      simpa only [capDisk, BoundaryCollapse.norm_diskMap, cappingArc_norm] using
        congrArg (fun z : Complex.ClosedUnitDisc => ‖z.val‖) hX
    have hy' : ‖y.val‖ = 1 := by
      simpa only [capDisk, BoundaryCollapse.norm_diskMap, cappingArc_norm] using
        congrArg (fun z : Complex.ClosedUnitDisc => ‖z.val‖) hY
    exact cap_boundary_fiber b hb x y hx' hy' hx h'
  · have hx' : ‖x.val‖ = 1 := by
      simpa only [capDisk, BoundaryCollapse.norm_diskMap, cappingArc_norm] using
        congrArg (fun z : Complex.ClosedUnitDisc => ‖z.val‖) hX
    have hy' : ‖y.val‖ = 1 := by
      simpa only [capDisk, BoundaryCollapse.norm_diskMap, cappingArc_norm] using
        congrArg (fun z : Complex.ClosedUnitDisc => ‖z.val‖) hY
    exact cap_boundary_fiber b hb x y hx' hy' hx h'

theorem isOpen_planarInterior (b : ℕ) (hb : 0 < b) :
    IsOpen ((freeSideSet 0 b)ᶜ : Set (Quot (OrientableRel 0 b))) := by
  letI : T2Space (Quot (OrientableRel 0 b)) := orientable_quotient_t2 0 b (Or.inr hb)
  exact (show IsClosed (freeSideSet 0 b) from
    (isCompact_iUnion fun j => isCompact_range (continuous_freeArc 0 b j)).isClosed).isOpen_compl

/-- On the complement of the true free sides, the capping is an actual
open embedding, including the central vertex and the paired seams. -/
theorem isOpenEmbedding_planarCapping (b : ℕ) (hb : 0 < b) :
    IsOpenEmbedding (fun z : ((freeSideSet 0 b)ᶜ : Set (Quot (OrientableRel 0 b))) =>
      planarCapping b hb z.val) := by
  let U : Set (Quot (OrientableRel 0 b)) := (freeSideSet 0 b)ᶜ
  let F := planarCapping b hb
  let f : U → SphereRepresentative := F ∘ Subtype.val
  have hU : IsOpen U := isOpen_planarInterior b hb
  have hF : Continuous F := continuous_planarCapping b hb
  have hq := hF.isClosedMap.isQuotientMap hF (surjective_planarCapping b hb)
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (hF.comp continuous_subtype_val)
  · exact fun x y he => Subtype.ext (cap_quotient_fiber b hb x y x.property he)
  · intro s hs
    change IsOpen (f '' s)
    apply (hq.isOpen_preimage).mp
    have he : F ⁻¹' (f '' s) = Subtype.val '' s := by
      ext x
      constructor
      · rintro ⟨y, hy, hEq⟩
        exact ⟨y, hy, (cap_quotient_fiber b hb y x y.property hEq)⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
    rw [he]
    exact hU.isOpenEmbedding_subtypeVal.isOpenMap s hs

/-- The center of the capped original free boundary, with its native label. -/
def planarCapCenter (b : ℕ) (hb : 0 < b) (j : Fin b) : SphereRepresentative :=
  planarCappingMatchingSphere b hb
    (Quot.mk (planarCappingMatching b).relation ((planarCappingMatching b).arc (planarCappingSlots b (j, 1)) 0))

/-- The entire original free circle collapses to its one specified center. -/
theorem planarCapping_freeArc (b : ℕ) (hb : 0 < b) (j : Fin b) (t : unitInterval) :
    planarCapping b hb (freeArc 0 b j t) = planarCapCenter b hb j := by
  have he : (matchingBenchmarkHomeomorph 0 b).symm (freeArc 0 b j t) =
      Quot.mk (matching 0 b).relation ((matching 0 b).arc (B 0 b j 1) t) := by
    apply (matchingBenchmarkHomeomorph 0 b).injective
    simp only [Homeomorph.apply_symm_apply, matchingBenchmarkHomeomorph_mk, freeArc]
  simp only [planarCapping, Function.comp_apply, he, Quot.lift_mk]
  change planarCappingMatchingSphere b hb
      (Quot.mk (planarCappingMatching b).relation (capDisk b hb ((matching 0 b).arc (B 0 b j 1) t))) =
      planarCapCenter b hb j
  rw [capDisk_free]
  rfl

/-- Different original free sides give different actual points of the sphere. -/
theorem planarCapCenter_injective (b : ℕ) (hb : 0 < b) : Function.Injective (planarCapCenter b hb) := by
  intro i j h
  have he := planarCappingCornerLabel_eq_of_fiber b hb _ _ ((planarCappingMatchingSphere b hb).injective h)
  simpa only [planarCappingCornerLabel_slot, show (1 : Fin 2) ≠ 0 by decide, if_false, Option.some.injEq] using he

/-- An actual point away from free sides has a singleton global capping fiber. -/
theorem eq_of_planarCapping_eq_of_notMem_freeSideSet (b : ℕ) (hb : 0 < b)
    {x y : Quot (OrientableRel 0 b)} (hx : x ∉ freeSideSet 0 b)
    (h : planarCapping b hb x = planarCapping b hb y) : x = y :=
  cap_quotient_fiber b hb x y hx h

/-- The complete fiber of a cap center is the original free circle. -/
theorem planarCapping_eq_center_iff (b : ℕ) (hb : 0 < b) (j : Fin b)
    (x : Quot (OrientableRel 0 b)) :
    planarCapping b hb x = planarCapCenter b hb j ↔ x ∈ freeCircleSet 0 b j := by
  constructor
  · intro h
    by_cases hx : x ∈ freeSideSet 0 b
    · obtain ⟨k, t, rfl⟩ := mem_iUnion.mp hx
      have hk : k = j := planarCapCenter_injective b hb ((planarCapping_freeArc b hb k t).symm.trans h)
      subst k
      exact mem_range_self t
    · have he : x = freeArc 0 b j 0 :=
        cap_quotient_fiber b hb x _ hx (h.trans (planarCapping_freeArc b hb j 0).symm)
      exact ⟨0,he.symm⟩
  · rintro ⟨t, rfl⟩
    exact planarCapping_freeArc b hb j t


end WP.Topology.StandardOrientable

end PlanarCappingMap
