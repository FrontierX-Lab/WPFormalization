import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPureCurveGraphPantsPaths

/-! The number of available cuffs organizes the geometric pants graph
argument on the original surface and with any prescribed partial cut. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.Statements WP.V5.GenuineChildCut

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}

/-- The finite unordered set of original projected geodesics in a full
reference pants system. -/
def originalPantsCurveTraces (D : ReferencePants R P g) : Finset (Set (OrbitSurface R.val)) := by
  classical
  exact Finset.univ.image (fun i => curveTrace (D.axis i))

@[simp] theorem mem_originalPantsCurveTraces (D : ReferencePants R P g)
    (x : Set (OrbitSurface R.val)) : x ∈ originalPantsCurveTraces D ↔
      ∃ i, curveTrace (D.axis i) = x := by
  classical
  simp only [originalPantsCurveTraces,Finset.mem_image,Finset.mem_univ,true_and]

private theorem original_pants_curve_trace_injective (D : ReferencePants R P g) :
    Function.Injective (fun i => curveTrace (D.axis i)) := by
  intro i j he
  change curveTrace (D.axis i) = curveTrace (D.axis j) at he
  by_contra hij
  let z := projection R.val ((D.axis i).axis 0)
  have hz : z ∈ curveTrace (D.axis i) := mem_image_of_mem _ (mem_range_self 0)
  exact Set.disjoint_left.mp (D.disjoint i j hij) hz (he ▸ hz)

@[simp] theorem originalPantsCurveTraces_card (D : ReferencePants R P g) :
    (originalPantsCurveTraces D).card = pantsDimension g n := by
  classical
  rw [originalPantsCurveTraces,Finset.card_image_of_injective _
    (original_pants_curve_trace_injective D),Finset.card_univ,Fintype.card_fin]

private theorem originalPantsCurveTraces_pairwise_disjoint (D : ReferencePants R P g) :
    (↑(originalPantsCurveTraces D) : Set (Set (OrbitSurface R.val))).Pairwise Disjoint := by
  intro a ha b hb hNe
  obtain ⟨i,hi⟩ := (mem_originalPantsCurveTraces D a).mp ha
  obtain ⟨j,hj⟩ := (mem_originalPantsCurveTraces D b).mp hb
  exact hi ▸ hj ▸ D.disjoint i j (fun h => hNe (hi.symm.trans (h ▸ hj)))

/-- An original simple curve compatible with the retained partial cut. -/
abbrev ActualSimpleCurveApartFrom (A : Finset (Set (OrbitSurface R.val))) :=
  {a : ActualSimpleOriginalCurve R.val // ∀ c ∈ A, Disjoint (curveTrace a.val) c}

private theorem actual_curve_apart_from_not_mem (A : Finset (Set (OrbitSurface R.val)))
    (a : ActualSimpleCurveApartFrom A) : curveTrace a.val.val ∉ A := by
  intro h
  let z := projection R.val (a.val.val.axis 0)
  have hz : z ∈ curveTrace a.val.val := mem_image_of_mem _ (mem_range_self 0)
  exact Set.disjoint_left.mp (a.property _ h) hz hz

/-- Any finite family of compatible actual projected geodesics can be
retained when extending to a full reference pants system. -/
theorem exists_actual_reference_pants_containing_traces
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) (A : Finset (Set (OrbitSurface R.val)))
    (hCard : A.card ≤ pantsDimension g n)
    (hCurve : ∀ x ∈ A, ∃ a : ActualSimpleOriginalCurve R.val, curveTrace a.val = x)
    (hDisjoint : (↑A : Set (Set (OrbitSurface R.val))).Pairwise Disjoint) :
    ∃ E : ReferencePants R P g, A ⊆ originalPantsCurveTraces E := by
  classical
  let e : Fin A.card ≃ (↑A : Type) := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let a (i : Fin A.card) := (hCurve (e i).val (e i).property).choose
  have ha (i : Fin A.card) : curveTrace (a i).val = (e i).val :=
    (hCurve (e i).val (e i).property).choose_spec
  have hSimple : IsSimpleCut R.val (fun i => (a i).val) := by
    refine ⟨fun i => (a i).property,?_⟩
    intro i j hij
    change Disjoint (curveTrace (a i).val) (curveTrace (a j).val)
    rw [ha i,ha j]
    exact hDisjoint (e i).property (e j).property (fun h => hij (e.injective (Subtype.ext h)))
  let ι : Fin A.card ↪ Fin (pantsDimension g n) := Fin.castLEEmb hCard
  obtain ⟨E,hE,_⟩ := exists_actual_reference_pants_extending_simple_cut R l P D
    (fun i => (a i).val) hSimple ι
  refine ⟨E,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  exact (mem_originalPantsCurveTraces E x).mpr ⟨ι i,(congrArg curveTrace (hE i)).trans
    ((ha i).trans (congrArg Subtype.val hi))⟩

private theorem actual_same_pants_curve_traces_permutation (D E : ReferencePants R P g)
    (h : originalPantsCurveTraces D = originalPantsCurveTraces E) :
    ∃ σ : Equiv.Perm (Fin (pantsDimension g n)), ∀ j,
      curveTrace (E.axis j) = curveTrace (D.axis (σ j)) := by
  have hJ (j : Fin (pantsDimension g n)) : ∃ i, curveTrace (E.axis j) = curveTrace (D.axis i) := by
    have hj := (mem_originalPantsCurveTraces E _).mpr ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := (mem_originalPantsCurveTraces D _).mp (h.symm ▸ hj)
    exact ⟨i,hi.symm⟩
  choose f hf using hJ
  have hInj : Function.Injective f := fun i j hij => original_pants_curve_trace_injective E
    (by change curveTrace (E.axis i) = curveTrace (E.axis j); rw [hf i,hf j,hij])
  exact ⟨Equiv.ofBijective f ⟨hInj,Finite.injective_iff_surjective.mp hInj⟩,hf⟩

/-- Higher-rank connectivity follows by induction over the number of
remaining cuffs. The input curve paths and rank-one moves refer to the
same original partial cut, and the full output uses actual geometric moves. -/
theorem actual_geometric_pants_paths_by_partial_cut_induction
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hCurve : ∀ (A : Finset (Set (OrbitSurface R.val))) (D : ReferencePants R P g),
      A ⊆ originalPantsCurveTraces D → A.card + 2 ≤ pantsDimension g n →
      ∀ a b : ActualSimpleCurveApartFrom A,
        Relation.ReflTransGen (fun x y : ActualSimpleCurveApartFrom A =>
          ActualCurveTraceStep x.val y.val) a b)
    (hRankOne : ∀ (A : Finset (Set (OrbitSurface R.val))) (D E : ReferencePants R P g),
      A.card + 1 = pantsDimension g n → A ⊆ originalPantsCurveTraces D →
      A ⊆ originalPantsCurveTraces E → Relation.ReflTransGen (OriginalGeometricPantsMove l) D E)
    (A : Finset (Set (OrbitSurface R.val))) (D E : ReferencePants R P g)
    (hD : A ⊆ originalPantsCurveTraces D) (hE : A ⊆ originalPantsCurveTraces E) :
    Relation.ReflTransGen (OriginalGeometricPantsMove l) D E := by
  classical
  let m := pantsDimension g n
  let T := fun D : ReferencePants R P g => originalPantsCurveTraces D
  have hAll : ∀ k : ℕ, ∀ A : Finset (Set (OrbitSurface R.val)), m-A.card = k →
      ∀ D E, A ⊆ T D → A ⊆ T E → Relation.ReflTransGen (OriginalGeometricPantsMove l) D E := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A hk D E hD hE
      have hC : A.card ≤ m := (Finset.card_le_card hD).trans_eq (originalPantsCurveTraces_card D)
      by_cases he : A.card = m
      · have hEqD : A = T D := Finset.eq_of_subset_of_card_le hD (by simp [T,he,m])
        have hEqE : A = T E := Finset.eq_of_subset_of_card_le hE (by simp [T,he,m])
        obtain ⟨σ,hσ⟩ := actual_same_pants_curve_traces_permutation D E (hEqD.symm.trans hEqE)
        exact Relation.ReflTransGen.single (.reorder σ hσ)
      by_cases hOne : A.card + 1 = m
      · exact hRankOne A D E hOne hD hE
      have hR : A.card + 2 ≤ m := by omega
      have hNew (F : ReferencePants R P g) (hF : A ⊆ T F) :
          ∃ a : ActualSimpleCurveApartFrom A, curveTrace a.val.val ∈ T F := by
        have hNe : ¬ T F ⊆ A := by
          intro hh
          have := Finset.card_le_card hh
          have hFC : (T F).card = m := originalPantsCurveTraces_card F
          omega
        have hNot : ¬ ∀ x, x ∈ T F → x ∈ A := hNe
        push Not at hNot
        obtain ⟨x,hx,hxA⟩ := hNot
        obtain ⟨i,hi⟩ := (mem_originalPantsCurveTraces F x).mp hx
        refine ⟨⟨⟨F.axis i,F.simple i⟩,?_⟩,?_⟩
        · intro c hc
          exact hi.symm ▸ originalPantsCurveTraces_pairwise_disjoint F hx (hF hc)
            (fun h => hxA (h.symm ▸ hc))
        · change curveTrace (F.axis i) ∈ T F
          rwa [hi]
      have hFibre (a : ActualSimpleCurveApartFrom A) (F G : ReferencePants R P g)
          (hF : A ⊆ T F) (hG : A ⊆ T G)
          (haF : curveTrace a.val.val ∈ T F) (haG : curveTrace a.val.val ∈ T G) :
          Relation.ReflTransGen (OriginalGeometricPantsMove l) F G := by
        let B := insert (curveTrace a.val.val) A
        have hB : B.card = A.card + 1 :=
          Finset.card_insert_of_notMem (actual_curve_apart_from_not_mem A a)
        have hLt : m-B.card < k := by omega
        exact ih (m-B.card) hLt B rfl F G (Finset.insert_subset haF hF)
          (Finset.insert_subset haG hG)
      have hEdge (a b : ActualSimpleCurveApartFrom A)
          (hDis : Disjoint (curveTrace a.val.val) (curveTrace b.val.val)) :
          ∃ F : ReferencePants R P g, A ⊆ T F ∧
            curveTrace a.val.val ∈ T F ∧ curveTrace b.val.val ∈ T F := by
        let B := insert (curveTrace a.val.val) (insert (curveTrace b.val.val) A)
        have hCard : B.card ≤ m :=
          (Finset.card_insert_le _ _).trans
            ((Nat.add_le_add_right (Finset.card_insert_le _ _) _).trans hR)
        have hRep (c : Set (OrbitSurface R.val)) (hc : c ∈ B) :
            ∃ u : ActualSimpleOriginalCurve R.val, curveTrace u.val = c := by
          simp only [B,Finset.mem_insert] at hc
          rcases hc with rfl | rfl | hc
          · exact ⟨a.val,rfl⟩
          · exact ⟨b.val,rfl⟩
          · obtain ⟨i,hi⟩ := (mem_originalPantsCurveTraces D c).mp (hD hc)
            exact ⟨⟨D.axis i,D.simple i⟩,hi⟩
        have hDisj : (↑B : Set (Set (OrbitSurface R.val))).Pairwise Disjoint := by
          intro x hx y hy hXY
          change x ∈ B at hx
          change y ∈ B at hy
          simp only [B,Finset.mem_insert] at hx hy
          rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
          · exact (hXY rfl).elim
          · exact hDis
          · exact a.property _ hy
          · exact hDis.symm
          · exact (hXY rfl).elim
          · exact b.property _ hy
          · exact (a.property _ hx).symm
          · exact (b.property _ hx).symm
          · exact originalPantsCurveTraces_pairwise_disjoint D (hD hx) (hD hy) hXY
        obtain ⟨F,hF⟩ := exists_actual_reference_pants_containing_traces l D B hCard hRep hDisj
        refine ⟨F,fun x hx => hF ?_,hF (Finset.mem_insert_self _ _),hF ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      obtain ⟨a,ha⟩ := hNew D hD
      obtain ⟨b,hb⟩ := hNew E hE
      have hPath := hCurve A D hD hR a b
      clear hNew
      induction hPath generalizing E with
      | refl => exact hFibre a D E hD hE ha hb
      | @tail b c _ hBC ihPath =>
        rcases hBC with hEq | hDis
        · exact ihPath E hE (hEq.symm ▸ hb)
        · obtain ⟨F,hF,hBF,hCF⟩ := hEdge b c hDis
          exact (ihPath F hF hBF).trans (hFibre c F E hF hE hCF hb)
  exact hAll (m-A.card) A rfl D E hD hE

end WP.V5.BoundaryRelabelProposal
