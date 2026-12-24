import Papers.WP.Proof.RandomGeometry.PantsWindowCount

/-! Actual ordered disjoint two-cusp waists in fixed physical windows.
No collar-smallness assumption is made: disjointness remains in the count. -/
noncomputable section
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Critical.DisjointPants
open WP.External WP.RandomGeometry MeasureTheory
open scoped ENNReal
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r : ℕ}

abbrev OrderedTuple (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :=
  {γ : H.OrderedPlanarTuple X 2 L r //
    ∀ i j, i ≠ j → T.disjoint (γ.val i) (γ.val j)}

def windowCount (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (I : Fin r → Set ℝ) : ℕ :=
  Nat.card {γ : OrderedTuple T (r:=r) X L // ∀ i, H.length (γ.val.val i) ∈ I i}

def starToTuple (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    PantsStarShortTuple T (r:=r) X L → OrderedTuple T (r:=r) X L := fun p =>
  ⟨pantsStarShortTupleToActual T hg X L p,
    T.orbit_disjoint p.1.val X p.2.val p.2.property.1⟩

lemma starToTuple_bijective (hg : 1 ≤ g) (hr : 0 < r)
    (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    Function.Bijective (starToTuple T (r:=r) hg X L) := by
  constructor
  · intro a b hab
    exact pantsStarShortTupleToActual_injective T hg X L (congrArg Subtype.val hab)
  · intro γ
    have htypes : ∀ i, ∃ S : Finset (Fin n),
        H.planarSide (γ.val.val i) = some S ∧ S.card = 2 := fun i =>
      ((H.mem_shortPlanar X 2 L (γ.val.val i)).1 (γ.val.property.2 i)).2
    choose S hS hcard using htypes
    obtain ⟨o,ho,_⟩ := T.orbit_partition X γ.val.val γ.val.property.1
      (fun i => H.planar_simple _ _ (hS i)) γ.property
    have he (i : Fin r) := planar_two_cusp_leaf_labels (T.cut o) (T.cut_stable o)
      i (S i) ((T.planarSide_iff o X γ.val.val ho hg i (S i)).1 (hS i)) (hcard i)
    choose leaf hp _hlabels using he
    let f := pantsCutLabels (T.cut o) leaf hp
    let e0 : Fin r := ⟨0,hr⟩
    let A := pantsCutStarIso (T.cut o) leaf hp (T.cut_connected o) e0 g (T.cut_euler o)
    let p : PantsStarOrbit T g n r := ⟨o,f,⟨A⟩⟩
    refine ⟨⟨p,γ.val.val,ho,?_⟩,?_⟩
    · intro i
      exact ((H.mem_shortPlanar X 2 L (γ.val.val i)).1 (γ.val.property.2 i)).1
    · exact Subtype.ext (Subtype.ext rfl)

def starTupleEquiv (hg : 1 ≤ g) (hr : 0 < r)
    (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    PantsStarShortTuple T (r:=r) X L ≃ OrderedTuple T (r:=r) X L :=
  Equiv.ofBijective (starToTuple T hg X L) (starToTuple_bijective T hg hr X L)

lemma orbitSum_eq_count (hg : 1 ≤ g) (hr : 0 < r)
    (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (I : Fin r → Set ℝ) (hIL : ∀ i, I i ⊆ Set.Icc 0 L) :
    (∑' o : PantsStarOrbit T g n r, T.orbitSum o.val (pantsWindowTest I) X) =
      (windowCount T X L I : ℝ≥0∞) := by
  classical
  simp_rw [pantsOrbitShort_weighted_sum T _ X L _ (pantsWindowTest_support I L hIL)]
  rw [← ENNReal.tsum_sigma]
  have he := (starTupleEquiv T hg hr X L).tsum_eq
    (fun γ => pantsWindowTest I (fun i => H.length (γ.val.val i)))
  change (∑' p : PantsStarShortTuple T X L,
    pantsWindowTest I (fun i => H.length (p.2.val i))) = _
  change (∑' p : PantsStarShortTuple T X L,
    pantsWindowTest I (fun i => H.length (p.2.val i))) = _ at he
  rw [he]
  let p := fun γ : OrderedTuple T (r:=r) X L => ∀ i, H.length (γ.val.val i) ∈ I i
  have hs := tsum_subtype {γ : OrderedTuple T (r:=r) X L | p γ}
    (fun _ => (1 : ℝ≥0∞))
  calc
    _ = ∑' γ : OrderedTuple T (r:=r) X L,
        ({γ : OrderedTuple T (r:=r) X L | p γ}).indicator (fun _ => (1 : ℝ≥0∞)) γ := by
      apply tsum_congr
      intro γ
      by_cases hp : p γ <;> simp [pantsWindowTest,Set.indicator,p,hp]
    _ = ∑' _ : {γ : OrderedTuple T (r:=r) X L | p γ}, (1 : ℝ≥0∞) := hs.symm
    _ = _ := by
      rw [tsum_fintype]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      change (Fintype.card {γ : OrderedTuple T (r:=r) X L // p γ} : ℝ≥0∞) =
        (Nat.card {γ : OrderedTuple T (r:=r) X L // p γ} : ℝ≥0∞)
      rw [Nat.card_eq_fintype_card]

set_option linter.style.haveILetI false in
lemma windowCount_zero (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (I : Fin 0 → Set ℝ) : windowCount T X L I = 1 := by
  classical
  let a : H.OrderedPlanarTuple X 2 L 0 :=
    ⟨Fin.elim0,(fun i => Fin.elim0 i),(fun i => Fin.elim0 i)⟩
  let b : OrderedTuple T (r:=0) X L := ⟨a,fun i => Fin.elim0 i⟩
  let c : {γ : OrderedTuple T (r:=0) X L // ∀ i, H.length (γ.val.val i) ∈ I i} :=
    ⟨b,fun i => Fin.elim0 i⟩
  letI : Unique {γ : OrderedTuple T (r:=0) X L // ∀ i, H.length (γ.val.val i) ∈ I i} :=
    ⟨⟨c⟩,fun x => by
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact Fin.elim0 i⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

end WP.V5.Critical.DisjointPants
