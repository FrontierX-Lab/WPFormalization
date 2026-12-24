import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverSingleton
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreCapMeans
import Papers.WP.Proof.Geometry.ActualNativeTwoCutChambers
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.ActualSelectedCutoff

/-! Disjointness of the actual individual-score cap chambers in P.2 and P.3. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicThin WP.RandomGeometry

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (X : G.Moduli g n (fun _ => 0)) (t : ℝ) (marks : Set ℝ)
local notation "B" => A.model g n X
local notation "l" => chosenSourceLift (BorderedGeometry.surface B)
local notation "C" => NativeScoreCapCandidates A hc T β X t marks
local instance : DiscreteTopology (l).group := chosenSourceLift_discrete (B).surface
local instance : IsCancelSMul (l).group ℍ := chosenSourceLift_free (B).surface

/-- The physical cap selected by the marked screen on this same candidate. -/
def nativeScoreCapVertex (s : C) :
    Fin (descriptor B (hc g n X) l (β X) s.2.2.val).components :=
  s.2.2.property.some.vertexEquiv.symm (originalCapOrbitChild T s.2.1)

/-- The actual planar cusp labels inside the selected native chamber. -/
def nativeScoreCapPlanarLabels (s : C) : Finset (Fin n) :=
  (descriptor B (hc g n X) l (β X) s.2.2.val).cuspSet
    {nativeScoreCapVertex A hc T β X t marks s}

/-- The actual open chamber supporting the variational trial. -/
def nativeScoreCapChamber (s : C) : Set (OrbitSurface (l).group) :=
  let ω := s.2.2.val
  let F := MarkedCut.orderedCut (l).group (nativeTuple B (hc g n X) l ω)
  let q := nativeMarkedCutChildPoint B (hc g n X) l (β X) ω
    (nativeScoreCapVertex A hc T β X t marks s)
  ambientComponentImage (l).group F q

private theorem native_score_cap_selected_shape (hg : 1 ≤ g) (s : C) :
    let D := descriptor B (hc g n X) l (β X) s.2.2.val
    D.edgeVertex (0,0) ≠ D.edgeVertex (0,1) ∧
    ∃ b : Fin 2, D.edgeVertex (0,b) = nativeScoreCapVertex A hc T β X t marks s ∧
      D.genus (D.edgeVertex (0,b)) = 0 ∧
      (nativeScoreCapPlanarLabels A hc T β X t marks s).card = s.1.val + 2 := by
  intro D
  obtain ⟨hsep,b,hbg,_,hbc⟩ := native_planar_singleton_shape A hc T X (chosenSourceLift (A.model g n X).surface) (β X) s.2
  let I := s.2.2.property.some
  have hb : I.vertexEquiv (D.edgeVertex (0,b)) = originalCapOrbitChild T s.2.1 :=
    original_cap_orbit_child_unique T hg s.2.1 _
      ((I.genus_eq (D.edgeVertex (0,b))).trans hbg)
  have hvertex : D.edgeVertex (0,b) = nativeScoreCapVertex A hc T β X t marks s :=
    I.vertexEquiv.eq_symm_apply.mpr hb
  refine ⟨hsep,b,hvertex,hbg,?_⟩
  change (D.cuspSet {nativeScoreCapVertex A hc T β X t marks s}).card = _
  rwa [←hvertex]

theorem native_score_cap_planar_labels_card (hg : 1 ≤ g) (s : C) :
    (nativeScoreCapPlanarLabels A hc T β X t marks s).card = s.1.val + 2 :=
  (native_score_cap_selected_shape A hc T β X t marks hg s).2.choose_spec.2.2

private def widenScoreWaist (s : C) (W : ℝ)
    (hW : (B).curves.length (s.2.2.val.val 0) ≤ W) : Window B 1 W :=
  ⟨s.2.2.val.val,s.2.2.val.property.1,s.2.2.val.property.2.1,
    s.2.2.val.property.2.2.1,fun i => Fin.eq_zero i ▸ hW⟩

/-- A simultaneous actual cut of distinct score-marked caps in a common
short length bound, retaining the individual trial data. -/
def nativeScoreCapWindow {r : ℕ} (hg : 1 ≤ g) (W : ℝ) (hW : W < 2*epsilon)
    (a : Fin r → C) (ha : Function.Injective a)
    (hLength : ∀ i, (B).curves.length ((a i).2.2.val.val 0) ≤ W) : Window B r W := by
  let γ i := (a i).2.2.val.val 0
  have hγ : Function.Injective γ := (native_score_cap_waist_injective A hc T β hg X t marks).comp ha
  refine ⟨γ,hγ,fun i => (a i).2.2.val.property.2.1 0,?_,hLength⟩
  intro i j hij
  let E := primitiveEquiv (B).surface (hc g n X) (B).curves l
  have hNative (i : Fin r) : Classes.length (l).group (E (γ i)) < 2*epsilon := by
    rw [primitiveEquiv_length]
    exact (hLength i).trans_lt hW
  exact (WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_disjoint_iff (B).surface
    (hc g n X) (B).curves l _ _).mp (short_classes_traces_disjoint (l).group
      (E (γ i)) (E (γ j)) (hNative i) (hNative j) (E.injective.ne (hγ.ne hij)))

private theorem native_score_pair_window_singleton (hg : 1 ≤ g) (W : ℝ) (hW : W < 2*epsilon)
    (a : Fin 2 → C) (ha : Function.Injective a)
    (hLength : ∀ i, (B).curves.length ((a i).2.2.val.val 0) ≤ W) (i : Fin 2) :
    keepOnlyMarkedWindow (nativeScoreCapWindow A hc T β X t marks hg W hW a ha hLength) i =
      widenScoreWaist A hc T β X t marks (a i) W (hLength i) := by
  apply Subtype.ext
  funext j
  rw [Fin.eq_zero j]
  rfl

/-- The simultaneous actual pair descriptor carries each original
singleton's selected planar cusp labels. -/
theorem native_score_cap_pair_planar_sides (hg : 1 ≤ g) (W : ℝ) (hW : W < 2*epsilon)
    (a : Fin 2 → C) (ha : Function.Injective a)
    (hLength : ∀ i, (B).curves.length ((a i).2.2.val.val 0) ≤ W) :
    let σ := nativeScoreCapWindow A hc T β X t marks hg W hW a ha hLength
    let D := descriptor B (hc g n X) l (β X) σ
    ∀ i, D.PlanarSide i (nativeScoreCapPlanarLabels A hc T β X t marks (a i)) := by
  intro σ D
  let τ := keepOnlyMarkedWindow σ
  let D₁ (i : Fin 2) := descriptor B (hc g n X) l (β X) (τ i)
  let ω (i : Fin 2) := widenScoreWaist A hc T β X t marks (a i) W (hLength i)
  have he (i : Fin 2) : τ i = ω i :=
    native_score_pair_window_singleton A hc T β X t marks hg W hW a ha hLength i
  have hData (i : Fin 2) := native_score_cap_selected_shape A hc T β X t marks hg (a i)
  let b (i : Fin 2) : Fin 2 := (hData i).2.choose
  have hSep (i : Fin 2) : (D₁ i).edgeVertex (0,0) ≠ (D₁ i).edgeVertex (0,1) := by
    dsimp only [D₁]
    rw [he i]
    exact (hData i).1
  let κ := nativeTuple B (hc g n X) l σ
  let hi := nativeTuple_injective B (hc g n X) l σ
  let hs := nativeTuple_simple B (hc g n X) l σ
  let hd := nativeTuple_disjoint B (hc g n X) l σ
  let hf := source_lift_finite_area (B).surface (hc g n X) l
  intro i
  let U := MarkedCut.nativeTwoCutSide (l).group κ hi hs hd hf (β X) i (b i)
  have hSide := MarkedCut.nativeTwoCutSide_isSide (l).group κ hi hs hd hf (β X) hSep i (b i)
  have hGenus := MarkedCut.nativeTwoCutSide_genus (l).group κ hi hs hd hf (β X) hSep i (b i)
  have hCusp := MarkedCut.nativeTwoCutSide_cuspSet (l).group κ hi hs hd hf (β X) i (b i)
  have hPlanar : (D₁ i).genus ((D₁ i).edgeVertex (0,b i)) = 0 := by
    dsimp only [D₁]; rw [he i]
    exact (hData i).2.choose_spec.2.1
  have hLabels : (D₁ i).cuspSet {(D₁ i).edgeVertex (0,b i)} =
      nativeScoreCapPlanarLabels A hc T β X t marks (a i) := by
    have hTransport := congrArg
      (fun w : Window B 1 W =>
        let Q := descriptor B (hc g n X) l (β X) w
        Q.cuspSet {Q.edgeVertex (0,b i)}) (he i)
    refine hTransport.trans ?_
    change (descriptor B (hc g n X) l (β X) (ω i)).cuspSet
      {(descriptor B (hc g n X) l (β X) (ω i)).edgeVertex (0,b i)} = _
    have hx : (descriptor B (hc g n X) l (β X) (ω i)).edgeVertex (0,b i) =
        nativeScoreCapVertex A hc T β X t marks (a i) := (hData i).2.choose_spec.1
    rw [hx]
    rfl
  change D.SideGenus U ((D₁ i).genus ((D₁ i).edgeVertex (0,b i))) at hGenus
  rw [hPlanar] at hGenus
  exact ⟨U,hSide,hGenus,hCusp.trans hLabels⟩

private theorem native_score_cap_pair_geometry (hg : 1 ≤ g) (W : ℝ) (hW : W < 2*epsilon)
    (s s' : C) (hne : s ≠ s') (hLen : (B).curves.length (s.2.2.val.val 0) ≤ W)
    (hLen' : (B).curves.length (s'.2.2.val.val 0) ≤ W) :
    let S := nativeScoreCapPlanarLabels A hc T β X t marks
    let V := nativeScoreCapChamber A hc T β X t marks
    (Disjoint (V s) (V s') ↔ Disjoint (S s) (S s')) ∧
      ((¬ (S s ⊂ S s' ∨ S s' ⊂ S s)) → Disjoint (V s) (V s')) := by
  intro S V₀
  let a : Fin 2 → C := ![s,s']
  have hInjective : Function.Injective a := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne h).elim
    · exact (hne h.symm).elim
    · rfl
  have hLength (i : Fin 2) : (B).curves.length ((a i).2.2.val.val 0) ≤ W := by
    fin_cases i
    · exact hLen
    · exact hLen'
  let σ := nativeScoreCapWindow A hc T β X t marks hg W hW a hInjective hLength
  let τ := keepOnlyMarkedWindow σ
  let ω (i : Fin 2) := widenScoreWaist A hc T β X t marks (a i) W (hLength i)
  have hSame (i : Fin 2) : τ i = ω i :=
    native_score_pair_window_singleton A hc T β X t marks hg W hW a hInjective hLength i
  let D (w : Window B 1 W) := descriptor B (hc g n X) l (β X) w
  have hData (i : Fin 2) := native_score_cap_selected_shape A hc T β X t marks hg (a i)
  let b (i : Fin 2) : Fin 2 := (hData i).2.choose
  have hSep (i : Fin 2) : (D (τ i)).edgeVertex (0,0) ≠ (D (τ i)).edgeVertex (0,1) := by
    rw [hSame i]
    exact (hData i).1
  have hP (i : Fin 2) : (D (τ i)).genus ((D (τ i)).edgeVertex (0,b i)) = 0 := by
    rw [hSame i]
    exact (hData i).2.choose_spec.2.1
  have hVertex (i : Fin 2) : (D (ω i)).edgeVertex (0,b i) =
      nativeScoreCapVertex A hc T β X t marks (a i) := (hData i).2.choose_spec.1
  have hC (i : Fin 2) : (D (τ i)).cuspSet {(D (τ i)).edgeVertex (0,b i)} =
      nativeScoreCapPlanarLabels A hc T β X t marks (a i) := by
    rw [hSame i]
    change (D (ω i)).cuspSet {(D (ω i)).edgeVertex (0,b i)} =
      (D (ω i)).cuspSet {nativeScoreCapVertex A hc T β X t marks (a i)}
    rw [hVertex i]
  let V (i : Fin 2) (w : Window B 1 W) :=
    let F := MarkedCut.orderedCut (l).group (nativeTuple B (hc g n X) l w)
    let q := nativeMarkedCutChildPoint B (hc g n X) l (β X) w ((D w).edgeVertex (0,b i))
    ambientComponentImage (l).group F q
  have hV (i : Fin 2) : V i (τ i) = nativeScoreCapChamber A hc T β X t marks (a i) := by
    rw [hSame i]
    change (let F := MarkedCut.orderedCut (l).group (nativeTuple B (hc g n X) l (ω i))
            ambientComponentImage (l).group F (nativeMarkedCutChildPoint B (hc g n X) l (β X)
              (ω i) ((D (ω i)).edgeVertex (0,b i)))) = _
    rw [hVertex i]
    rfl
  let κ := nativeTuple B (hc g n X) l σ
  let hi := nativeTuple_injective B (hc g n X) l σ
  let hs := nativeTuple_simple B (hc g n X) l σ
  let hd := nativeTuple_disjoint B (hc g n X) l σ
  let hf := source_lift_finite_area (B).surface (hc g n X) l
  have hE := WP.V5.Stage1.OriginalMarkedCut.cut_euler B (hc g n X) l κ hi hs hd (β X)
    (A.topology g n X).2 (A.cusped g n X)
  rw [(A.topology g n X).1] at hE
  have hNoNest : (¬ (S s ⊂ S s' ∨ S s' ⊂ S s)) → Disjoint (V₀ s) (V₀ s') := by
    intro h
    have hIncomp : ¬ ((D (τ 0)).cuspSet {(D (τ 0)).edgeVertex (0,b 0)} ⊂
        (D (τ 1)).cuspSet {(D (τ 1)).edgeVertex (0,b 1)} ∨
      (D (τ 1)).cuspSet {(D (τ 1)).edgeVertex (0,b 1)} ⊂
        (D (τ 0)).cuspSet {(D (τ 0)).edgeVertex (0,b 0)}) := by
      rw [hC 0,hC 1]
      exact h
    have hDis := MarkedCut.native_two_cut_incomparable_planar_chambers_disjoint (l).group κ hi hs hd hf
      (β X) hg hE hSep b hP hIncomp
    change Disjoint (V 0 (τ 0)) (V 1 (τ 1)) at hDis
    rw [hV 0,hV 1] at hDis
    exact hDis
  refine ⟨⟨?_,?_⟩,hNoNest⟩
  · intro h
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    have hM (i : Fin 2) : j ∈ (D (τ i)).cuspSet {(D (τ i)).edgeVertex (0,b i)} := by
      rw [hC i]
      fin_cases i
      · exact hj
      · exact hj'
    have hJ (i : Fin 2) : (D (τ i)).cuspVertex j = (D (τ i)).edgeVertex (0,b i) := by
      simpa only [MulticurveCutData.cuspSet,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.mem_singleton] using hM i
    have hOverlap := MarkedCut.native_two_cut_chambers_overlap_of_shared_cusp (l).group κ hi hs hd hf
      (β X) b j hJ
    change ¬ Disjoint (V 0 (τ 0)) (V 1 (τ 1)) at hOverlap
    rw [hV 0,hV 1] at hOverlap
    exact hOverlap h
  · intro h
    have hNP (i : Fin 2) : (nativeScoreCapPlanarLabels A hc T β X t marks (a i)).Nonempty :=
      Finset.card_pos.mp (by rw [(hData i).2.choose_spec.2.2]; omega)
    apply hNoNest
    rintro (h₁|h₁)
    · obtain ⟨j,hj⟩ := hNP 0
      exact Finset.disjoint_left.mp h hj ((Finset.ssubset_iff_subset_ne.mp h₁).1 hj)
    · obtain ⟨j,hj⟩ := hNP 1
      exact Finset.disjoint_left.mp h ((Finset.ssubset_iff_subset_ne.mp h₁).1 hj) hj

/-- Distinct short score-window candidates have disjoint original open
chambers exactly when their planar cusp sets are disjoint. -/
theorem native_score_cap_chambers_disjoint_iff
    (hg : 1 ≤ g) (W : ℝ) (hW : W < 2*epsilon)
    (s s' : C) (hne : s ≠ s') (hLen : (B).curves.length (s.2.2.val.val 0) ≤ W)
    (hLen' : (B).curves.length (s'.2.2.val.val 0) ≤ W) :
    Disjoint (nativeScoreCapChamber A hc T β X t marks s)
      (nativeScoreCapChamber A hc T β X t marks s') ↔
      Disjoint (nativeScoreCapPlanarLabels A hc T β X t marks s)
        (nativeScoreCapPlanarLabels A hc T β X t marks s') :=
  (native_score_cap_pair_geometry A hc T β X t marks hg W hW s s' hne hLen hLen').1

/-- Deleting the strict nesting pairs leaves pairwise disjoint physical
chambers at the original individual score radii. -/
theorem native_score_cap_chambers_disjoint_of_nonnested
    (hg : 1 ≤ g) (W : ℝ) (hW : W < 2*epsilon)
    (s s' : C) (hne : s ≠ s') (hLen : (B).curves.length (s.2.2.val.val 0) ≤ W)
    (hLen' : (B).curves.length (s'.2.2.val.val 0) ≤ W)
    (hNo : ¬ (nativeScoreCapPlanarLabels A hc T β X t marks s ⊂
      nativeScoreCapPlanarLabels A hc T β X t marks s' ∨
      nativeScoreCapPlanarLabels A hc T β X t marks s' ⊂
      nativeScoreCapPlanarLabels A hc T β X t marks s)) :
    Disjoint (nativeScoreCapChamber A hc T β X t marks s)
      (nativeScoreCapChamber A hc T β X t marks s') :=
  (native_score_cap_pair_geometry A hc T β X t marks hg W hW s s' hne hLen hLen').2 hNo

/-- The physical strict nesting sector in the score window, with outer cap first. -/
def nativeScoreCapNestedPairs : Finset (C × C) :=
  let S := nativeScoreCapPlanarLabels A hc T β X t marks
  Finset.univ.filter (fun q => S q.2 ⊂ S q.1)

/-- A surplus of native candidates over the marked failures and the two
endpoints of every nesting pair provides the original disjoint trials. -/
theorem native_score_cap_retained_selection
    (hg : 1 ≤ g) (W : ℝ) (hW : W < 2*epsilon)
    (hLen : ∀ s : C, (B).curves.length (s.2.2.val.val 0) ≤ W)
    (bad : C → Prop) (r : ℕ)
    (hEnough : r + (Finset.univ.filter bad).card +
      2*(nativeScoreCapNestedPairs A hc T β X t marks).card ≤ Fintype.card C) :
    ∃ f : Fin r → C, Function.Injective f ∧ (∀ i, ¬bad (f i)) ∧
      Pairwise (fun i j => Disjoint (nativeScoreCapChamber A hc T β X t marks (f i))
        (nativeScoreCapChamber A hc T β X t marks (f j))) := by
  let S := nativeScoreCapPlanarLabels A hc T β X t marks
  let R := nativeScoreCapNestedPairs A hc T β X t marks
  let D := R.image Prod.fst ∪ R.image Prod.snd
  let A₀ := (Finset.univ : Finset C) \ D
  let U := A₀ \ Finset.univ.filter bad
  have h₀ : Fintype.card C ≤ A₀.card + D.card := by
    rw [←Finset.card_univ (α := C)]
    exact Finset.card_le_card_sdiff_add_card
  have h₁ : A₀.card ≤ U.card + (Finset.univ.filter bad).card :=
    Finset.card_le_card_sdiff_add_card
  have h₂ : D.card ≤ 2*R.card := by
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
  have hU : r ≤ U.card := by
    change r + (Finset.univ.filter bad).card + 2*R.card ≤ Fintype.card C at hEnough
    omega
  let f : Fin r ↪ C := ((Fin.castLEEmb hU).trans U.equivFin.symm.toEmbedding).trans
    (Function.Embedding.subtype _)
  have hmem (i : Fin r) : f i ∈ U := ((U.equivFin.symm) (Fin.castLE hU i)).property
  refine ⟨f,f.injective,?_,?_⟩
  · intro i hi
    exact (Finset.mem_sdiff.mp (hmem i)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  · intro i j hij
    have hNo := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hmem i)).1).2
    have h₀ : ¬ S (f i) ⊂ S (f j) := fun h =>
      hNo (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd
        (show (f j,f i) ∈ R from Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
    have h₁ : ¬ S (f j) ⊂ S (f i) := fun h =>
      hNo (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst
        (show (f i,f j) ∈ R from Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
    exact native_score_cap_chambers_disjoint_of_nonnested A hc T β X t marks hg W hW
      (f i) (f j) (f.injective.ne hij) (hLen _) (hLen _) (fun h => h.elim h₀ h₁)

end WP.V5.DenseCapCount
