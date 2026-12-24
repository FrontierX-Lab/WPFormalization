import Papers.WP.Proof.Local.AnnularSecondMoment.MixedCutSlice
import Papers.WP.Proof.Combinatorics.ProfileAggregate.MixedEdgeWindow
import Papers.WP.Proof.Coefficients.V5LeadingFixedDensity.Parameters
import Papers.WP.Proof.Combinatorics.ParentBudget.Budget

/-! The finite mixed cut templates retain the same original ordered edges,
the chosen root, the marked waist and the actual root cusp count. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology

namespace WP.V5.Stage1.MixedCarrierWaist
open WP.External WP.External.HyperbolicPacking WP.Critical WP.RandomGeometry
open WP.V5.Stage1.CarrierCut WP.V5.Stage1.ProfileAggregate WP.V5.Stage1.ProfileNonleading
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.ParentBudget

/-- The cut rank is fixed by the window. A marked root is recorded along
with its actual genus and cusp count and with the chosen physical edge. -/
abbrev MixedTemplate (r M : ℕ) :=
  Σ q : Fin (r+2), (Fin r × Fin 2 → Fin q.val) × Fin q.val × Fin r × Fin (M+3) × Fin (M+3)

namespace MixedTemplate
variable {r M : ℕ}

def skeleton (t : MixedTemplate r M) : CutSkeleton r t.1.val := ⟨t.2.1⟩
abbrev root (t : MixedTemplate r M) := t.2.2.1
abbrev waist (t : MixedTemplate r M) := t.2.2.2.1
abbrev genus (t : MixedTemplate r M) := t.2.2.2.2.1.val
abbrev cusps (t : MixedTemplate r M) := t.2.2.2.2.2.val
def roots (t : MixedTemplate r M) : Finset (Fin t.1.val) := {t.root}
def rootGenus (t : MixedTemplate r M) : Fin t.1.val → ℕ := fun _ => t.genus
def rootCusps (t : MixedTemplate r M) : Fin t.1.val → ℕ := fun _ => t.cusps

def Valid (t : MixedTemplate r M) : Prop :=
  t.skeleton.Connected ∧
    (t.skeleton.edgeVertex (t.waist,0) ∉ t.roots ∧ t.skeleton.edgeVertex (t.waist,1) ∉ t.roots) ∧
    (∀ f, f ≠ t.waist → t.skeleton.edgeVertex (f,0) ∈ t.roots ∨ t.skeleton.edgeVertex (f,1) ∈ t.roots) ∧
    Stable t.genus (t.skeleton.degree t.root+t.cusps)

lemma roots_card (t : MixedTemplate r M) : t.roots.card = 1 := Finset.card_singleton _

end MixedTemplate

private theorem leadingWithOffset_zero_eq_mixed {n r q : ℕ} (S : CutSkeleton r q)
    (U : Finset (Fin q)) (h a : Fin q → ℕ) (σ : Fin n → Fin q)
    (hU : ∀ v ∈ U, a v = h v) :
    cutAllocationLeadingWithOffset (S.cutData a σ) U 0 ↔ mixedAllocationLeading S U h a := by
  have hSum : (∑ v ∈ U,a v) = ∑ v ∈ U,h v := Finset.sum_congr rfl hU
  unfold cutAllocationLeadingWithOffset mixedAllocationLeading
  change (_ = 0 ∧ _) ↔ _
  rw [Nat.add_zero]
  change ((∑ v ∈ U,a v) = 0 ∧ _) ↔ _
  rw [hSum]
  rfl

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

private abbrev Marks (g n r M : ℕ) :=
  Σ o : T.Orbit g n r, {p : Fin (T.cut o).components × Fin r //
    MixedNonleadingEligible (T.cut o) M p.1 p.2}

private theorem mixedTemplate_count_cap {n r M : ℕ} (D : MulticurveCutData n r)
    (p : Fin D.components × Fin r) (hp : MixedNonleadingEligible D M p.1 p.2) :
    2*D.genus p.1+CutGraphData.cuspCount D p.1+CutGraphData.degree D p.1 ≤ M+2 := by
  have he := hp.1
  rw [CutGraphData.boundaryCount_eq] at he
  omega

private def encode {g n r M : ℕ} (a : Marks T g n r M) : MixedTemplate r M := by
  let D := T.cut a.1
  let p := a.2.val
  have hQ : D.components ≤ r+1 := connected_components_le D (T.cut_connected a.1)
  have hC := mixedTemplate_count_cap D p a.2.property
  exact ⟨⟨D.components,by omega⟩,D.edgeVertex,p.1,p.2,⟨D.genus p.1,by omega⟩,
    ⟨CutGraphData.cuspCount D p.1,by omega⟩⟩

private theorem encode_valid {g n r M : ℕ} (a : Marks T g n r M) : (encode T a).Valid := by
  let D := T.cut a.1
  let p := a.2.val
  have hmark := a.2.property
  have hConn := T.cut_connected a.1
  refine ⟨hConn,?_,?_,?_⟩
  · constructor
    · intro h
      exact hmark.2.1 ⟨0,Finset.mem_singleton.mp h⟩
    · intro h
      exact hmark.2.1 ⟨1,Finset.mem_singleton.mp h⟩
  · intro e he
    obtain ⟨s,hs⟩ := hmark.2.2.1 e he
    fin_cases s
    · exact Or.inl (Finset.mem_singleton.mpr hs)
    · exact Or.inr (Finset.mem_singleton.mpr hs)
  · have hs := T.cut_stable a.1 p.1
    rw [CutGraphData.boundaryCount_eq] at hs
    change Stable (D.genus p.1) (CutGraphData.degree D p.1+CutGraphData.cuspCount D p.1)
    rw [Nat.add_comm]
    exact hs

private def encodedRootedOrbit {g n r M : ℕ} (a : Marks T g n r M) : RootedOrbits T (encode T a).skeleton (encode T a).roots
      (encode T a).rootGenus (g:=g) (n:=n) := by
  let D := T.cut a.1
  let E := CutGraphData.actualSkeletonRealization D
  refine ⟨a.1,⟨E,?_⟩⟩
  intro v hv
  have he : v = a.2.val.1 := Finset.mem_singleton.mp hv
  subst v
  rfl

private theorem encodedRootedOrbit_mem {g n r M : ℕ} (a : Marks T g n r M)
    (hLarge : 2*genusDeficit r (encode T a).1.val (encode T a).roots (encode T a).rootGenus+
      (Finset.univ \ (encode T a).roots).card+16 ≤ g) :
    encodedRootedOrbit T a ∈ mixedNonleadingClassSet T (encode T a).skeleton
      (encode T a).roots (encode T a).rootGenus (encode T a).rootCusps g n := by
  let t := encode T a
  let D := T.cut a.1
  let E := CutGraphData.actualSkeletonRealization D
  let o := encodedRootedOrbit T a
  have hU : t.roots.Nonempty := Finset.card_pos.mp (by rw [MixedTemplate.roots_card]; decide)
  have hConn := (encode_valid T a).1
  have hr : ∀ v∈t.roots,E.genus v = t.rootGenus v := by
    intro v hv
    have he : v = a.2.val.1 := Finset.mem_singleton.mp hv
    subst v
    rfl
  have hC : ∀ v∈t.roots,cutCuspHistogram E.cusps v = t.rootCusps v := by
    intro v hv
    have he : v = a.2.val.1 := Finset.mem_singleton.mp hv
    subst v
    exact (E.cuspCount_eq a.2.val.1).symm
  have hMarker : ¬mixedAllocationLeading t.skeleton t.roots t.rootGenus E.genus := by
    intro hm
    have hl := (leadingWithOffset_zero_eq_mixed t.skeleton t.roots t.rootGenus E.genus E.cusps hr).mpr hm
    have he := cutAllocationLeadingWithOffset_isomorphism E.isomorphism.symm t.roots 0
    have hx : t.roots.map E.isomorphism.symm.vertexEquiv.toEmbedding = {a.2.val.1} := by
      unfold MixedTemplate.roots
      rw [Finset.map_singleton]
      rfl
    exact a.2.property.2.2.2 (hx ▸ he.mp hl)
  have he := selected_assignments_eq_of_realization T t.skeleton hConn t.roots hU t.rootGenus
    hLarge o E hr
  apply Finset.mem_filter.mpr
  refine ⟨(rootedClassSet_mem_iff_realization T t.skeleton t.roots t.rootGenus hConn hU
    hLarge t.rootCusps o).mpr ⟨E,hr,hC⟩,?_⟩
  rw [he.1]
  exact hMarker

private abbrev GoodTemplate (r M : ℕ) := {t : MixedTemplate r M // t.Valid}

private abbrev ClassesOverTemplate (g n : ℕ) {r M : ℕ} (t : GoodTemplate r M) :=
  ↥(mixedNonleadingClassSet T t.val.skeleton t.val.roots t.val.rootGenus t.val.rootCusps g n)

private abbrev deficitThreshold {r M : ℕ} (t : MixedTemplate r M) :=
  2*genusDeficit r t.1.val t.roots t.rootGenus+(Finset.univ \ t.roots).card+16

private def encodeClass {g n r M : ℕ} (hG : ∀ t : GoodTemplate r M, deficitThreshold t.val ≤ g)
    (a : Marks T g n r M) : Σ t : GoodTemplate r M, ClassesOverTemplate T g n t :=
  ⟨⟨encode T a,encode_valid T a⟩,
    ⟨encodedRootedOrbit T a,encodedRootedOrbit_mem T a (hG ⟨encode T a,encode_valid T a⟩)⟩⟩

private theorem encodeClass_injective {g n r M : ℕ}
    (hG : ∀ t : GoodTemplate r M, deficitThreshold t.val ≤ g) :
    Function.Injective (encodeClass T (g:=g) (n:=n) (r:=r) (M:=M) hG) := by
  intro a b hab
  rcases a with ⟨o,⟨pa,ha⟩⟩
  rcases b with ⟨p,⟨pb,hb⟩⟩
  have hO := congrArg (fun t : Σ t : GoodTemplate r M, ClassesOverTemplate T g n t => t.2.val.val) hab
  change o = p at hO
  subst p
  have hC := congrArg (fun t : Σ t : GoodTemplate r M, ClassesOverTemplate T g n t => t.1.val.root.val) hab
  have hE := congrArg (fun t : Σ t : GoodTemplate r M, ClassesOverTemplate T g n t => t.1.val.waist) hab
  change pa.1.val = pb.1.val at hC
  change pa.2 = pb.2 at hE
  have hSame : pa = pb := Prod.ext (Fin.ext hC) hE
  subst pb
  rfl

private theorem mixed_volume_le_template_sum {g n r M : ℕ}
    (hG : ∀ t : GoodTemplate r M, deficitThreshold t.val ≤ g) (x : Fin r → ℝ) :
    (∑ o : T.Orbit g n r,(mixedCutMultiplicity (T.cut o) M : ℝ)*(T.cut o).volumeProduct G x) ≤
      ∑ t : GoodTemplate r M,
        ∑ o ∈ mixedNonleadingClassSet T t.val.skeleton t.val.roots t.val.rootGenus t.val.rootCusps g n,
          (T.cut o.val).volumeProduct G x := by
  let value (z : Σ t : GoodTemplate r M, ClassesOverTemplate T g n t) :=
    (T.cut z.2.val.val).volumeProduct G x
  let E : Marks T g n r M ↪ Σ t : GoodTemplate r M, ClassesOverTemplate T g n t :=
    ⟨encodeClass T hG,encodeClass_injective T hG⟩
  have splitSum :
      (∑ o : T.Orbit g n r,(mixedCutMultiplicity (T.cut o) M : ℝ)*(T.cut o).volumeProduct G x) =
        ∑ a : Marks T g n r M, (T.cut a.1).volumeProduct G x := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro o _
    simp [mixedCutMultiplicity,Fintype.card_subtype,Finset.sum_const,nsmul_eq_mul]
  rw [splitSum]
  calc
    _ = ∑ z ∈ Finset.univ.map E, value z := (Finset.sum_map Finset.univ E value).symm
    _ ≤ ∑ z : Σ t : GoodTemplate r M, ClassesOverTemplate T g n t, value z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ =>
        Finset.prod_nonneg (fun c _ => ENNReal.toReal_nonneg))
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro t _
      exact Finset.sum_coe_sort
        (mixedNonleadingClassSet T t.val.skeleton t.val.roots t.val.rootGenus t.val.rootCusps g n)
        (fun o => (T.cut o.val).volumeProduct G x)

/-- Summing the literal eligible mark count over all original cut orbits
preserves the linear volume bound. The finite template list and all
constants precede the individual surface, cusp labels and physical lengths. -/
theorem mixed_cut_multiplicity_volume_linear_bound
    (r M : ℕ) (W : ℝ) (hW : 0 ≤ W)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop, ∀ x : Fin r → ℝ, (∀ e, x e ∈ Icc 0 W) →
      (∑ o : T.Orbit (gs m) (ns m) r,
        (mixedCutMultiplicity (T.cut o) M : ℝ)*(T.cut o).volumeProduct G x) /
          cuspVolume G (gs m) (ns m) ≤ C*(gs m : ℝ) := by
  let I := GoodTemplate r M
  have hn := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  obtain ⟨a,b,ha,hb,hcompact⟩ := actual_parent_eventual_compact gs ns hg lam hlam hd
  obtain ⟨c,N,_hc,hN,hbudget⟩ := compact_parent_density_budget a b ha hb
  have hEach (t : I) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop, ∀ x : Fin r → ℝ,
      (∀ e, x e ∈ Icc 0 W) →
      (∑ o ∈ mixedNonleadingClassSet T t.val.skeleton t.val.roots
        t.val.rootGenus t.val.rootCusps (gs m) (ns m),(T.cut o.val).volumeProduct G x) /
          cuspVolume G (gs m) (ns m) ≤ C*(gs m : ℝ) := by
    have hRoot : ∀ i ∈ t.val.roots, Stable (t.val.rootGenus i) (t.val.skeleton.degree i+t.val.rootCusps i) := by
      intro i hi
      have he : i = t.val.root := Finset.mem_singleton.mp hi
      subst i
      exact t.property.2.2.2
    obtain ⟨C,B,hC,hB,g0,hBound⟩ := mixed_nonleading_class_volume_linear_bound T
      t.val.skeleton t.property.1 t.val.roots t.val.roots_card t.val.waist t.property.2.1
      t.property.2.2.1 t.val.rootGenus t.val.rootCusps hRoot W a b N hW ha hb hN
    refine ⟨C,hC,?_⟩
    filter_upwards [hg.eventually_ge_atTop (max g0 (Nat.ceil B+2)),
      hn.eventually_ge_atTop (max (∑ i ∈ t.val.roots,t.val.rootCusps i) (Nat.ceil B+2)),
      hcompact] with m hgm hnm hxm
    have hg₀ : g0 ≤ gs m := (le_max_left _ _).trans hgm
    have hgB : Nat.ceil B+2 ≤ gs m := (le_max_right _ _).trans hgm
    have hnB : Nat.ceil B+2 ≤ ns m := (le_max_right _ _).trans hnm
    have hn₀ := (le_max_left _ _).trans hnm
    have hsize : B ≤ min (2*(gs m : ℝ)-1) ((ns m-1 : ℕ) : ℝ) := by
      have hb' := Nat.le_ceil B
      have hgR : (Nat.ceil B : ℝ)+2 ≤ gs m := by exact_mod_cast hgB
      refine le_min (by linarith) ?_
      exact hb'.trans (by exact_mod_cast (show Nat.ceil B ≤ ns m-1 by omega))
    have hng := (hbudget (gs m) (ns m) (by omega) (by omega) hxm).2
    exact hBound (gs m) (ns m) hg₀ hn₀ hsize hng hxm
  choose C hC hBounds using hEach
  have hCsum : 0 ≤ ∑ t : I,C t := Finset.sum_nonneg (fun t _ => (hC t).le)
  refine ⟨1+∑ t : I,C t,by linarith,?_⟩
  have hAll := (eventually_all_finite (I := (univ : Set I)) Set.finite_univ).mpr
    (fun t _ => hBounds t)
  have hDef := (eventually_all_finite (I := (univ : Set I)) Set.finite_univ).mpr
    (fun t _ => hg.eventually_ge_atTop (deficitThreshold t.val))
  filter_upwards [hAll,hDef] with m hm hD
  intro x hx
  calc
    _ ≤ (∑ t : I, ∑ o ∈ mixedNonleadingClassSet T t.val.skeleton t.val.roots
          t.val.rootGenus t.val.rootCusps (gs m) (ns m),(T.cut o.val).volumeProduct G x) /
            cuspVolume G (gs m) (ns m) :=
      div_le_div_of_nonneg_right
        (mixed_volume_le_template_sum T (fun t => hD t (mem_univ _)) x) ENNReal.toReal_nonneg
    _ ≤ ∑ t : I,C t*(gs m : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum (fun t _ => hm t (mem_univ _) x hx)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end WP.V5.Stage1.MixedCarrierWaist
