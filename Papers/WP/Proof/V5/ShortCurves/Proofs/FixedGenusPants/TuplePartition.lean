import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedGenusPants.OriginalCatalogue
import Papers.WP.Proof.RandomGeometry.PantsMomentIntegration

/-! Exact all-genus ordered tuple/orbit bijection for the ORIGINAL N2 count.
The only cross-order input is SAME T ordinary restriction/gluing coherence.
No H.planarSide equation at genus zero, moment, or statistical law is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.HTMoments
open WP.External WP.RandomGeometry WP.Critical WP.V5.Task2.ShortCurves MeasureTheory
open scoped Classical ENNReal
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (RG : MulticurveRestrictionGeometry G H T)
  (C : CollarGeometry G H T) {g n r : ℕ}

include RG C in
theorem original_tuple_cut_leaves (X : G.Moduli g n (fun _ => 0))
    (γ : Fin r → H.Primitive g n X) (hinj : Function.Injective γ)
    (htype : ∀ i, hasPlanarCuspSide T (γ i) 2) (L : ℝ)
    (hL : L < 2*Real.arsinh 1) (hlength : ∀ i, H.length (γ i) ≤ L) :
    ∃ o : T.Orbit g n r, T.orbitMem o X γ ∧
      ∃ leaf : Fin r → Fin (T.cut o).components,
        ∀ e, PantsLeafData (T.cut o) e (leaf e) := by
  have hsimple : ∀ i, H.simple (γ i) := fun i => original_pants_simple T (γ i) (htype i)
  have hdisjoint : ∀ i j, i ≠ j → T.disjoint (γ i) (γ j) := by
    intro i j hij
    exact C.shortSimple_disjoint _ _ (hinj.ne hij) (hsimple i) (hsimple j)
      ((hlength i).trans_lt hL) ((hlength j).trans_lt hL)
  obtain ⟨o, ho, _⟩ := T.orbit_partition X γ hinj hsimple hdisjoint
  have heach (e : Fin r) : ∃ c : Fin (T.cut o).components, PantsLeafData (T.cut o) e c := by
    obtain ⟨p, hp, v, hv⟩ := (original_pants_iff_one_edge_leaf T (γ e)).mp (htype e)
    let q := RG.restrictOrbit (singletonEdge e) o
    have hq : T.orbitMem q X (fun _ => γ e) := by
      simpa only [q, singleEdge_apply] using RG.orbitMem_restrict (singletonEdge e) o X γ ho
    have heq : q = p := orbitMem_unique T q p X (fun _ => γ e) hq hp
    subst p
    obtain ⟨R⟩ := RG.cut_restrict (singletonEdge e) o
    obtain ⟨c, _hmap, hc⟩ := coarse_pants_leaf_lifts R v hv (T.cut_stable o)
    exact ⟨c, hc⟩
  choose leaf hleaf using heach
  exact ⟨o, ho, leaf, hleaf⟩

include RG in
theorem star_curve_original_pants (o : PantsStarOrbit T g n r)
    (X : G.Moduli g n (fun _ => 0)) (γ : Fin r → H.Primitive g n X)
    (hγ : T.orbitMem o.val X γ) (i : Fin r) : hasPlanarCuspSide T (γ i) 2 := by
  let f := pantsOrbitLabel T o
  let I := pantsOrbitLabelIso T o
  have hc := isomorphism_pants_leaf I i i.succ (pantsStar_leafData g n r f i)
  let q := RG.restrictOrbit (singletonEdge i) o.val
  have hq : T.orbitMem q X (fun _ => γ i) := by
    simpa only [q, singleEdge_apply] using RG.orbitMem_restrict (singletonEdge i) o.val X γ hγ
  obtain ⟨R⟩ := RG.cut_restrict (singletonEdge i) o.val
  have hcoarse := fine_pants_leaf_descends R (I.vertexEquiv i.succ) hc
  exact (original_pants_iff_one_edge_leaf T (γ i)).mpr ⟨q, hq, R.vertexMap _, hcoarse⟩

def starToOriginal (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    PantsStarShortTuple T (r:=r) X L → OriginalPantsTuple T X L r := fun p =>
  ⟨p.2.val, T.orbit_injective p.1.val X p.2.val p.2.property.1,
    fun i => (mem_originalShortPants T X L (p.2.val i)).mpr
      ⟨p.2.property.2 i, star_curve_original_pants T RG p.1 X p.2.val p.2.property.1 i⟩⟩

theorem starToOriginal_injective (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    Function.Injective (starToOriginal T RG (r:=r) X L) := by
  rintro ⟨o,a⟩ ⟨p,b⟩ hab
  have hγ : a.val = b.val := congrArg Subtype.val hab
  have hop : o = p := Subtype.ext (orbitMem_unique T o.val p.val X a.val a.property.1
    (hγ ▸ b.property.1))
  subst p
  congr 1
  exact Subtype.ext hγ

include C in
theorem starToOriginal_surjective (hr : 0 < r)
    (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (hL : L < 2*Real.arsinh 1) :
    Function.Surjective (starToOriginal T RG (r:=r) X L) := by
  intro γ
  have hl : ∀ i, H.length (γ.val i) ≤ L :=
    fun i => ((mem_originalShortPants T X L (γ.val i)).mp (γ.property.2 i)).1
  have ht : ∀ i, hasPlanarCuspSide T (γ.val i) 2 :=
    fun i => ((mem_originalShortPants T X L (γ.val i)).mp (γ.property.2 i)).2
  obtain ⟨o,ho,leaf,hleaf⟩ := original_tuple_cut_leaves T RG C X γ.val γ.property.1 ht L hL hl
  let e0 : Fin r := ⟨0,hr⟩
  let f := pantsCutLabels (T.cut o) leaf hleaf
  let I := pantsCutStarIso (T.cut o) leaf hleaf (T.cut_connected o) e0 g (T.cut_euler o)
  let p : PantsStarOrbit T g n r := ⟨o,f,⟨I⟩⟩
  exact ⟨⟨p, γ.val, ho, hl⟩, Subtype.ext rfl⟩

def originalPantsTuplePartition (hr : 0 < r)
    (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (hL : L < 2*Real.arsinh 1) :
    PantsStarShortTuple T (r:=r) X L ≃ OriginalPantsTuple T X L r :=
  Equiv.ofBijective (starToOriginal T RG X L)
    ⟨starToOriginal_injective T RG X L, starToOriginal_surjective T RG C hr X L hL⟩

include RG C in
theorem original_factorial_orbit_sum (hr : 0 < r)
    (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (hL : L < 2*Real.arsinh 1) :
    (∑' o : PantsStarOrbit T g n r, T.orbitSum o.val (pantsLengthTest L) X) =
      ((planarCuspCount T X 2 L).descFactorial r : ℝ≥0∞) := by
  simp_rw [pantsOrbitShort_tsum_one T]
  rw [← ENNReal.tsum_sigma]
  exact ((originalPantsTuplePartition T RG C hr X L hL).tsum_eq (fun _ => (1 : ℝ≥0∞))).trans
    (original_pants_tuple_tsum_one T X L r)

include RG C in
theorem original_factorial_measurable (MI : MirzakhaniIntegration G H T)
    (hr : 0 < r) (L : ℝ) (hL : L < 2*Real.arsinh 1) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      ((planarCuspCount T X 2 L).descFactorial r : ℝ≥0∞)) := by
  have hm : Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      ∑' o : PantsStarOrbit T g n r, T.orbitSum o.val (pantsLengthTest L) X) :=
    Measurable.tsum (fun o => MI.orbitSum_measurable o.val _ (pantsLengthTest_measurable L))
  have he : (fun X : G.Moduli g n (fun _ => 0) =>
      ∑' o : PantsStarOrbit T g n r, T.orbitSum o.val (pantsLengthTest L) X) =
      (fun X => ((planarCuspCount T X 2 L).descFactorial r : ℝ≥0∞)) :=
    funext (fun X => original_factorial_orbit_sum T RG C hr X L hL)
  rw [he] at hm
  exact hm

include RG C in
theorem original_count_real_measurable (MI : MirzakhaniIntegration G H T)
    (L : ℝ) (hL : L < 2*Real.arsinh 1) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => (planarCuspCount T X 2 L : ℝ)) := by
  simpa only [Nat.descFactorial_one, ENNReal.toReal_natCast] using
    (original_factorial_measurable T RG C MI (r:=1) (by decide) L hL).ennreal_toReal

end WP.V5.Stage1.HTMoments
