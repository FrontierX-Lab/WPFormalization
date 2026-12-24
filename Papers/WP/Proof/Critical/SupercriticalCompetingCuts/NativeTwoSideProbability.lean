import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.NativeTwoSideLargeRank
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.AllSourceRanks
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PhysicalAreas
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.NativePhysicalFrontier

/-! The three branches of Lemma L.1 on one original native WP family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000
open Set MeasureTheory Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Classical BigOperators
universe u v w z

namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.SourceCuspLabels
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group)
local notation "WP₀" => G.Moduli g n (fun _ => 0)
local notation "B" X:max => A.model g n X
local notation "l" X:max => chosenAmbientWPLift W₀ g n X

private def nativeTwoSideRankEvent (r : ℕ) (hr : 0 < r)
    (p : TwoSideOrbit T g n r → Prop) (u : ℝ) : Set WP₀ :=
  {X | ∃ o : TwoSideOrbit T g n r, p o ∧
    ∃ σ : Window (B X) r (2*Real.pi*u*orbitFirstComplexity T hr o),
      Nonempty ((descriptor (B X) (hc g n X) (l X) (β X) σ).Isomorphism (T.cut o.val)) ∧
      (∑ i, (B X).curves.length (σ.val i)) ≤ 2*Real.pi*u*orbitFirstComplexity T hr o}

private theorem native_two_side_rank_event_le_integral {r : ℕ} (hr : 0 < r)
    (p : TwoSideOrbit T g n r → Prop) [Fintype {o : TwoSideOrbit T g n r // p o}]
    (u : ℝ) (m : ℝ≥0∞)
    (h : let K := {o : TwoSideOrbit T g n r // p o}
      let C (Y : WP₀) := ∑ o : K, nativeUnorderedTwoSideCount A hc T W₀ β Y o.val.val
        (2*Real.pi*u*orbitFirstComplexity T hr o.val)
      Measurable C ∧ (∫⁻ Y, C Y ∂wpProbability G g n) ≤ m) :
    wpProbability G g n (nativeTwoSideRankEvent A hc T W₀ β r hr p u) ≤ m := by
  apply (meas_le_lintegral₀ h.1.aemeasurable ?_).trans h.2
  intro Y hY
  obtain ⟨o,ho,σ,hI,hLen⟩ := hY
  let K := {o : TwoSideOrbit T g n r // p o}
  let F (s : K) := nativeUnorderedTwoSideCount A hc T W₀ β Y s.val.val
    (2*Real.pi*u*orbitFirstComplexity T hr s.val)
  have hOne : 1 ≤ F ⟨o,ho⟩ := native_unordered_two_side_one_le_of_window A hc T W₀ β Y o.val _ σ hI hLen
  change 1 ≤ ∑ a : K, F a
  exact hOne.trans (Finset.single_le_sum (f:=F) (fun _ _ => bot_le)
    (Finset.mem_univ (⟨o,ho⟩ : K)))

private def nativeSmallPlanarEvent (u : ℝ) : Set WP₀ :=
  {X | ∃ r : Fin (g+1), ∃ hr : 2 ≤ r.val, 2*r.val ≤ g ∧
    X ∈ nativeTwoSideRankEvent A hc T W₀ β r.val (by omega)
      (fun o => (twoSideAllocation T (by omega : 0 < r.val) o).1.val = 0) u}

private def nativePositiveEvent (u : ℝ) : Set WP₀ :=
  {X | ∃ t : Fin (g+1), X ∈ nativeTwoSideRankEvent A hc T W₀ β (t.val+1) (by omega)
    (fun o => 1 ≤ (twoSideAllocation T (by omega : 0 < t.val+1) o).1.val) u}

variable (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T)

include Slices in
private theorem native_small_planar_probability_bound (hg : 3 ≤ g) (hn : 1 ≤ n)
    (hLabels : SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g n) β (show WP.Stable g n by unfold WP.Stable; omega))
    (u : ℝ) (hu : 0 ≤ u) :
    wpProbability G g n (nativeSmallPlanarEvent A hc T W₀ β u) ≤ ENNReal.ofReal (allSmallPlanarIntegralBound P g n u) := by
  let E (r : Fin (g+1)) : Set WP₀ :=
    {X | ∃ hr : 2 ≤ r.val, 2*r.val ≤ g ∧ X ∈ nativeTwoSideRankEvent A hc T W₀ β r.val (by omega)
      (fun o => (twoSideAllocation T (by omega : 0 < r.val) o).1.val = 0) u}
  let W (r : ℕ) := if 2≤r ∧ 2*r≤g then planarIntegralBound P g n r u else 0
  have hW (r : ℕ) : 0 ≤ W r := by
    dsimp only [W]
    split_ifs with h
    · rw [←planar_allocation_sum]
      apply Finset.sum_nonneg
      intro a _
      unfold planarAllocationWeight
      split_ifs
      · exact allocationIntegralTerm_nonneg P g n _ _ _ _ hn (by omega) u
      · exact le_rfl
    · exact le_rfl
  have hE (r : Fin (g+1)) : wpProbability G g n (E r) ≤ ENNReal.ofReal (W r.val) := by
    by_cases hr : 2≤r.val ∧ 2*r.val≤g
    · have he : E r = nativeTwoSideRankEvent A hc T W₀ β r.val (by omega)
          (fun o => (twoSideAllocation T (by omega : 0 < r.val) o).1.val = 0) u := by
        ext X
        simp [E,hr.1,hr.2]
      rw [he,show W r.val = planarIntegralBound P g n r.val u from ite_eq_left hr]
      have hf : 0 < r.val := by omega
      have hInt := native_planar_two_side_rank_integral_bound A hc T W₀ β Slices hg hn hLabels hr.1 hr.2 u hu
      exact native_two_side_rank_event_le_integral A hc T W₀ β (r:=r.val) hf
        (fun o => (twoSideAllocation T hf o).1.val = 0) u (ENNReal.ofReal (planarIntegralBound P g n r.val u)) hInt
    · have he : E r = ∅ := by ext X; simp only [E,mem_ofPred_eq,mem_empty_iff_false]; tauto
      simp [he,W,hr]
  calc
    _ ≤ ∑ r : Fin (g+1), wpProbability G g n (E r) := finite_event_union _ E
    _ ≤ ∑ r : Fin (g+1), ENNReal.ofReal (W r.val) := Finset.sum_le_sum (fun r _ => hE r)
    _ = ENNReal.ofReal (∑ r : Fin (g+1), W r.val) :=
      (ENNReal.ofReal_sum_of_nonneg (fun r _ => hW r.val)).symm
    _ = _ := by congr 1; exact Fin.sum_univ_eq_sum_range W (g+1)

include Slices in
private theorem native_positive_probability_bound (hg : 3 ≤ g) (hn : 1 ≤ n)
    (hLabels : SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g n) β (show WP.Stable g n by unfold WP.Stable; omega))
    (u : ℝ) (hu : 0 ≤ u) :
    wpProbability G g n (nativePositiveEvent A hc T W₀ β u) ≤ ENNReal.ofReal (allPositiveIntegralBound P g n (g+1) u) := by
  let E (t : Fin (g+1)) := nativeTwoSideRankEvent A hc T W₀ β (t.val+1) (by omega)
    (fun o => 1 ≤ (twoSideAllocation T (by omega : 0 < t.val+1) o).1.val) u
  have hW (r : ℕ) : 0 ≤ positiveRankIntegralBound P g n (r+1) u := by
    rw [←positive_allocation_sum]
    apply Finset.sum_nonneg
    intro a _
    unfold positiveAllocationWeight
    split_ifs
    · exact allocationIntegralTerm_nonneg P g n _ _ _ _ hn (by omega) u
    · exact le_rfl
  have hE (t : Fin (g+1)) :
      wpProbability G g n (E t) ≤ ENNReal.ofReal (positiveRankIntegralBound P g n (t.val+1) u) := by
    have hf : 0 < t.val+1 := Nat.succ_pos _
    have hInt := native_positive_two_side_rank_integral_bound A hc T W₀ β Slices hg hn hLabels hf u hu
    exact native_two_side_rank_event_le_integral A hc T W₀ β (r:=t.val+1) hf
      (fun o => 1 ≤ (twoSideAllocation T hf o).1.val) u
      (ENNReal.ofReal (positiveRankIntegralBound P g n (t.val+1) u)) hInt
  calc
    _ ≤ ∑r : Fin (g+1), wpProbability G g n (E r) := finite_event_union _ E
    _ ≤ ∑r : Fin (g+1), ENNReal.ofReal (positiveRankIntegralBound P g n (r.val+1) u) :=
      Finset.sum_le_sum (fun r _ => hE r)
    _ = ENNReal.ofReal (∑r : Fin (g+1), positiveRankIntegralBound P g n (r.val+1) u) :=
      (ENNReal.ofReal_sum_of_nonneg (fun r _ => hW r.val)).symm
    _ = _ := by
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun r => positiveRankIntegralBound P g n (r+1) u) (g+1)

private def nativeCutOpenArea (X : WP₀) {r : ℕ} {W : ℝ}
    (σ : Window (B X) r W) (c : Fin (descriptor (B X) (hc g n X) (l X) (β X) σ).components) : ℝ :=
  letI : DiscreteTopology (l X).group := source_lift_discrete (B X).surface (l X)
  letI : IsCancelSMul (l X).group ℍ := source_lift_free (B X).surface (l X)
  let f := nativeTuple (B X) (hc g n X) (l X) σ
  let hi := nativeTuple_injective (B X) (hc g n X) (l X) σ
  let hs := nativeTuple_simple (B X) (hc g n X) (l X) σ
  let hd := nativeTuple_disjoint (B X) (hc g n X) (l X) σ
  let hf := source_lift_finite_area (B X).surface (hc g n X) (l X)
  let e := MarkedCut.componentEquiv (l X).group f hi hs hd hf (β X)
  (OrbitSurface.area (l X).group).real
    (GlobalFactory.componentImage (l X).group (MarkedCut.orderedCut (l X).group f) (e.symm c))

private theorem native_cut_open_area_eq (X : WP₀) {r : ℕ} {W : ℝ}
    (σ : Window (B X) r W) (c : Fin (descriptor (B X) (hc g n X) (l X) (β X) σ).components) :
    let D := descriptor (B X) (hc g n X) (l X) (β X) σ
    nativeCutOpenArea A hc W₀ β X σ c = 2*Real.pi*(2*(D.genus c:ℝ)+(D.boundaryCount c:ℝ)-2) := by
  let : DiscreteTopology (l X).group := source_lift_discrete (B X).surface (l X)
  let : IsCancelSMul (l X).group ℍ := source_lift_free (B X).surface (l X)
  exact MarkedCut.native_cut_component_area_real (l X).group (nativeTuple (B X) (hc g n X) (l X) σ)
    (nativeTuple_injective (B X) (hc g n X) (l X) σ)
    (nativeTuple_simple (B X) (hc g n X) (l X) σ)
    (nativeTuple_disjoint (B X) (hc g n X) (l X) σ)
    (source_lift_finite_area (B X).surface (hc g n X) (l X)) (β X) c

/-- Actual native common-boundary competitors of every rank. The areas are
physical areas of the original open chambers, with the single planar
separating waist excluded. -/
def nativeCompetingCommonBoundaryEvent (u : ℝ) : Set WP₀ :=
  {X | ∃ r : ℕ, 0 < r ∧ ∃ W : ℝ, ∃ σ : Window (B X) r W,
    let D := descriptor (B X) (hc g n X) (l X) (β X) σ
    TwoSide D ∧ (r = 1 → ∀ c, 0 < D.genus c) ∧
      ∀ c, (∑ i, (B X).curves.length (σ.val i)) ≤ u*nativeCutOpenArea A hc W₀ β X σ c}

private theorem native_two_sided_of_isomorphism {r : ℕ} {D E : MulticurveCutData n r}
    (I : D.Isomorphism E) (hD : TwoSide D) : TwoSide E := by
  refine ⟨?_,?_⟩
  · simpa only [Fintype.card_fin, hD.1] using (Fintype.card_congr I.vertexEquiv).symm
  · intro i he
    have h := congrArg I.symm.vertexEquiv he
    rw [I.symm.edge_eq,I.symm.edge_eq] at h
    cases hb : I.symm.flip i
    · exact hD.2 i (by simpa only [hb,Bool.false_eq_true,↓reduceIte] using h)
    · simp only [hb,↓reduceIte,show (0:Fin 2).rev=1 by decide,show (1:Fin 2).rev=0 by decide] at h
      exact hD.2 i h.symm

include hc W₀ in
private theorem native_window_length_nonneg (X : WP₀) {r : ℕ} {W : ℝ}
    (σ : Window (B X) r W) (j : Fin r) : 0 ≤ (B X).curves.length (σ.val j) := by
  let : DiscreteTopology (l X).group := source_lift_discrete (B X).surface (l X)
  let : IsCancelSMul (l X).group ℍ := source_lift_free (B X).surface (l X)
  let e := primitiveEquiv (B X).surface (hc g n X) (B X).curves (l X)
  rw [←primitiveEquiv_length (B X).surface (hc g n X) (B X).curves (l X)]
  exact (Classes.length_pos (l X).group (e (σ.val j))).le

private theorem native_competing_common_boundary_event_split (M u : ℝ)
    (hng : (n:ℝ) ≤ M*(g:ℝ)) (hu : 0 ≤ u) :
    nativeCompetingCommonBoundaryEvent A hc W₀ β u ⊆
      (nativePositiveEvent A hc T W₀ β u ∪ nativeSmallPlanarEvent A hc T W₀ β u) ∪
        nativeLargeTwoSideEvent A hc W₀ β M u := by
  intro X hX
  obtain ⟨r,hr,W,σ,hD,hNot,hLength⟩ := hX
  let D := descriptor (B X) (hc g n X) (l X) (β X) σ
  obtain ⟨p,⟨I⟩,_⟩ := exists_unique_catalogue A T hc X (β X) σ
  change D.Isomorphism (T.cut p) at I
  have hTwo : TwoSide (T.cut p) := native_two_sided_of_isomorphism I hD
  let o : TwoSideOrbit T g n r := ⟨p,hTwo⟩
  let R := orderedOrbitRealization T hr o
  let v (b : Fin 2) := R.vertices.symm b
  let w (b : Fin 2) := I.vertexEquiv.symm (v b)
  have hArea (b : Fin 2) : nativeCutOpenArea A hc W₀ β X σ (w b) =
      2*Real.pi*(orbitSideComplexity T hr o b : ℝ) := by
    have hG := I.genus_eq (w b)
    have hB := I.boundaryCount_eq (w b)
    simp only [w,Equiv.apply_symm_apply] at hG hB
    rw [native_cut_open_area_eq,←hG,hB,orbit_side_complexity_actual]
    have hs : 2 ≤ 2*(T.cut p).genus (v b)+(T.cut p).boundaryCount (v b) := by
      have hh := T.cut_stable p (v b)
      unfold Stable at hh
      omega
    change _ = 2*Real.pi*((2*(T.cut p).genus (v b)+(T.cut p).boundaryCount (v b)-2 : ℕ):ℝ)
    push_cast [Nat.cast_sub hs]
    ring
  have hFirst : (∑ i, (B X).curves.length (σ.val i)) ≤ 2*Real.pi*u*orbitFirstComplexity T hr o := by
    have h := hLength (w 0)
    rw [hArea] at h
    change _ ≤ 2*Real.pi*u*orbitSideComplexity T hr o 0
    exact h.trans_eq (by ring)
  let L := 2*Real.pi*u*orbitFirstComplexity T hr o
  have hEach (i : Fin r) : (B X).curves.length (σ.val i) ≤ L := by
    exact (Finset.single_le_sum (fun j _ => native_window_length_nonneg A hc W₀ X σ j)
      (Finset.mem_univ i)).trans hFirst
  let τ : Window (B X) r L := ⟨σ.val,σ.property.1,σ.property.2.1,σ.property.2.2.1,hEach⟩
  have hIso : Nonempty ((descriptor (B X) (hc g n X) (l X) (β X) τ).Isomorphism (T.cut p)) := ⟨I⟩
  have he := orderedOrbit_euler T hr o
  have hrBound : r ≤ g+1 := by omega
  by_cases hPos : 1 ≤ (twoSideAllocation T hr o).1.val
  · apply Or.inl
    apply Or.inl
    cases r with
    | zero => omega
    | succ t => exact ⟨⟨t,by omega⟩,o,hPos,τ,hIso,hFirst⟩
  · have hZero : (twoSideAllocation T hr o).1.val = 0 := by omega
    have hr2 : 2 ≤ r := by
      by_contra h
      have hOne : r = 1 := by omega
      have h := hNot hOne (w 0)
      have hG : (T.cut p).genus (v 0) = D.genus (w 0) := by
        simpa only [w,Equiv.apply_symm_apply] using I.genus_eq (w 0)
      have hRes : R.genus 0 = (T.cut p).genus (v 0) := by
        have h' := R.isomorphism.genus_eq (v 0)
        change R.genus (R.vertices (v 0)) = _ at h'
        simpa only [v,Equiv.apply_symm_apply] using h'
      change R.genus 0 = 0 at hZero
      exact (Nat.ne_of_gt h) (hG.symm.trans (hRes.symm.trans hZero))
    by_cases hSmall : 2*r ≤ g
    · apply Or.inl
      apply Or.inr
      exact ⟨⟨r,by omega⟩,hr2,hSmall,o,hZero,τ,hIso,hFirst⟩
    · apply Or.inr
      have hRank : (g:ℝ)/2 < r := by
        have h : (g:ℝ) < 2*(r:ℝ) := by exact_mod_cast (show g < 2*r by omega)
        linarith
      have hs := orbit_side_complexity_sum T hr o
      have heuler : orbitSideComplexity T hr o 0+orbitSideComplexity T hr o 1+2=2*g+n := by
        rw [hs]
        unfold complexity
        omega
      have hTotal : (orbitSideComplexity T hr o 0:ℝ)+(orbitSideComplexity T hr o 1:ℝ)+2 =
          2*(g:ℝ)+(n:ℝ) := by exact_mod_cast heuler
      have hLen (b : Fin 2) := hLength (w b)
      simp_rw [hArea] at hLen
      refine ⟨r,hr2,hRank,W,σ,hD,?_⟩
      have hp : 0 ≤ Real.pi*u := by positivity
      have h := mul_le_mul_of_nonneg_left hng hp
      have hSum := congrArg (fun x : ℝ => Real.pi*u*x) hTotal
      nlinarith only [hLen 0,hLen 1,hSum,h,hp]

include Slices MI in
/-- Lemma L.1 on the original physical native WP space, uniformly in
the boundary rank and original cusp allocation. -/
theorem original_native_competing_common_boundary_probability
    (M : ℝ) (hM : 0 < M) :
    ∃ u₀ C : ℝ, 0 < u₀ ∧ 0 < C ∧ ∃ g₀ n₀ : ℕ, 3 ≤ g₀ ∧ 2 ≤ n₀ ∧
      ∀ g n : ℕ, g₀ ≤ g → n₀ ≤ n → (n:ℝ) ≤ M*(g:ℝ) →
      ∀ (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
        ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group),
      (∀ hs : WP.Stable g n, SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g n) β hs) →
      ∀ u ∈ Ioc (0:ℝ) u₀, wpProbability G g n (nativeCompetingCommonBoundaryEvent A hc W₀ β u) ≤
        ENNReal.ofReal (C*(u^4+u^2/(g:ℝ))) := by
  obtain ⟨Cp,up,hCp,hup,_,gp,np,_,_,hP⟩ := all_positive_genus_integrals_uniform P M hM
  obtain ⟨Cs,us,hCs,hus,_,gs,ns,_,_,hS⟩ := all_small_planar_integrals_uniform P M hM
  obtain ⟨Cl,hCl,gl,_,hL⟩ := native_large_two_side_probability_uniform A hc T W₀ Slices MI M hM
  let u₀ := min up (min us 1)
  let C := Cp+Cs+Cl
  refine ⟨u₀,C,lt_min hup (lt_min hus (by norm_num)),by dsimp only [C]; positivity,
    max 3 (max gp (max gs gl)),max 2 (max np ns),le_max_left _ _,le_max_left _ _,?_⟩
  intro g n hg hn hng β hβ u hu
  have hg3 : 3 ≤ g := (le_max_left _ _).trans hg
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hgp : gp ≤ g := ((le_max_left _ _).trans (le_max_right _ _)).trans hg
  have hgs : gs ≤ g := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hg
  have hgl : gl ≤ g := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hg
  have hnp : np ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hns : ns ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hup' : u ≤ up := hu.2.trans (min_le_left _ _)
  have hus' : u ≤ us := hu.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu1 : u ≤ 1 := hu.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hPos : wpProbability G g n (nativePositiveEvent A hc T W₀ β u) ≤ ENNReal.ofReal (Cp*u^2/(g:ℝ)) :=
    (native_positive_probability_bound A hc T W₀ β Slices hg3 (by omega) (hβ _) u hu.1.le).trans
      (ENNReal.ofReal_le_ofReal (hP g n hgp hnp hng u ⟨hu.1.le,hup'⟩ (g+1)))
  have hPlanar : wpProbability G g n (nativeSmallPlanarEvent A hc T W₀ β u) ≤ ENNReal.ofReal (Cs*u^4) :=
    (native_small_planar_probability_bound A hc T W₀ β Slices hg3 (by omega) (hβ _) u hu.1.le).trans
      (ENNReal.ofReal_le_ofReal (hS g n hgs hns hng u ⟨hu.1.le,hus'⟩))
  have hLarge := hL g n hgl β hβ u ⟨hu.1,hu1⟩
  let E := nativePositiveEvent A hc T W₀ β u
  let F := nativeSmallPlanarEvent A hc T W₀ β u
  let U := nativeLargeTwoSideEvent A hc W₀ β M u
  calc
    _ ≤ wpProbability G g n ((E ∪ F) ∪ U) :=
      measure_mono (native_competing_common_boundary_event_split A hc T W₀ β M u hng hu.1.le)
    _ ≤ (wpProbability G g n E+wpProbability G g n F)+wpProbability G g n U :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ (ENNReal.ofReal (Cp*u^2/(g:ℝ))+ENNReal.ofReal (Cs*u^4))+ENNReal.ofReal (Cl*u^2/(g:ℝ)) :=
      add_le_add (add_le_add hPos hPlanar) hLarge
    _ = ENNReal.ofReal (Cp*u^2/(g:ℝ)+Cs*u^4+Cl*u^2/(g:ℝ)) := by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),
        ←ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [C]
      have hu4 : 0 ≤ u^4 := by positivity
      have hu2 : 0 ≤ u^2/(g:ℝ) := by positivity
      have hP' : Cp+Cl ≤ Cp+Cs+Cl := by linarith
      have hS' : Cs ≤ Cp+Cs+Cl := by linarith
      calc
        _ = (Cp+Cl)*(u^2/(g:ℝ))+Cs*u^4 := by ring
        _ ≤ (Cp+Cs+Cl)*(u^2/(g:ℝ))+(Cp+Cs+Cl)*u^4 :=
          add_le_add (mul_le_mul_of_nonneg_right hP' hu2) (mul_le_mul_of_nonneg_right hS' hu4)
        _ = _ := by ring

private def nativeCatalogueArea {r : ℕ} (D : MulticurveCutData n r)
    (c : Fin D.components) : ℝ :=
  2*Real.pi*(2*(D.genus c:ℝ)+(D.boundaryCount c:ℝ)-2)

private theorem native_cut_open_area_eq_catalogue (X : WP₀) {r : ℕ} {W : ℝ}
    (σ : Window (B X) r W) {D₀ : MulticurveCutData n r}
    (I : (descriptor (B X) (hc g n X) (l X) (β X) σ).Isomorphism D₀)
    (c : Fin (descriptor (B X) (hc g n X) (l X) (β X) σ).components) :
    nativeCutOpenArea A hc W₀ β X σ c = nativeCatalogueArea D₀ (I.vertexEquiv c) := by
  rw [native_cut_open_area_eq,nativeCatalogueArea,I.genus_eq,I.boundaryCount_eq]

private def nativeTwoSideMinCutoff {r : ℕ} (o : TwoSideOrbit T g n r) (u : ℝ) : ℝ :=
  let E := T.cut o.val
  let v : Fin 2 ≃ Fin E.components := finCongr o.property.1.symm
  min (u*nativeCatalogueArea E (v 0)) (u*nativeCatalogueArea E (v 1))

private theorem le_nativeTwoSideMinCutoff_iff {r : ℕ} (o : TwoSideOrbit T g n r) (u L : ℝ) :
    L ≤ nativeTwoSideMinCutoff T o u ↔ ∀ c, L ≤ u*nativeCatalogueArea (T.cut o.val) c := by
  let v : Fin 2 ≃ Fin (T.cut o.val).components := finCongr o.property.1.symm
  change L ≤ min (u*nativeCatalogueArea _ (v 0)) (u*nativeCatalogueArea _ (v 1)) ↔ _
  rw [le_min_iff]
  constructor
  · rintro ⟨h₀,h₁⟩ c
    obtain ⟨j,rfl⟩ := v.surjective c
    fin_cases j
    · exact h₀
    · exact h₁
  · intro h
    exact ⟨h (v 0),h (v 1)⟩

private theorem native_shape_length_sum_pos_iff (X : WP₀) {r : ℕ}
    (E : MulticurveCutData n r) (L : ℝ) :
    0 < nativeTwoSideShapeLengthSum A hc W₀ β E L (sumLengthTest r L) X ↔
    ∃ σ : Window (B X) r L,
      Nonempty ((descriptor (B X) (hc g n X) (l X) (β X) σ).Isomorphism E) ∧
        (∑ i, (B X).curves.length (σ.val i)) ≤ L := by
  unfold nativeTwoSideShapeLengthSum
  constructor
  · intro h
    by_contra hFalse
    have hz (σ : Window (B X) r L) :
        (if Nonempty ((descriptor (B X) (hc g n X) (l X) (β X) σ).Isomorphism E)
         then sumLengthTest r L (fun i => (B X).curves.length (σ.val i)) else 0) = 0 := by
      split_ifs with hi
      · have hn : ¬(∑ i, (B X).curves.length (σ.val i)) ≤ L := fun hh => hFalse ⟨σ,hi,hh⟩
        simp [sumLengthTest,hn]
      · rfl
    simp only [hz,tsum_zero,lt_irrefl] at h
  · rintro ⟨σ,hI,hL⟩
    have hk := ENNReal.le_tsum
      (f := fun τ : Window (B X) r L =>
        if Nonempty ((descriptor (B X) (hc g n X) (l X) (β X) τ).Isomorphism E)
        then sumLengthTest r L (fun i => (B X).curves.length (τ.val i)) else 0) σ
    simp only [hI,ite_true] at hk
    have hOne : sumLengthTest r L (fun i => (B X).curves.length (σ.val i)) = 1 := by
      simp [sumLengthTest,hL]
    exact (zero_lt_one' ℝ≥0∞).trans_le (hOne ▸ hk)

private def NativeAdmissibleTwoSideOrbit (r : ℕ) :=
  {o : TwoSideOrbit T g n r // r = 1 → ∀ c, 0 < (T.cut o.val).genus c}

private instance nativeAdmissibleTwoSideOrbitFinite (r : ℕ) :
    Finite (NativeAdmissibleTwoSideOrbit (g:=g) (n:=n) T r) := by
  dsimp [NativeAdmissibleTwoSideOrbit]
  infer_instance

private theorem native_competing_event_iff_positive_counts (u : ℝ) (X : WP₀) :
    X ∈ nativeCompetingCommonBoundaryEvent A hc W₀ β u ↔
      ∃ r : ℕ, ∃ o : NativeAdmissibleTwoSideOrbit (g:=g) (n:=n) T (r+1),
        let L := nativeTwoSideMinCutoff T o.val u
        0 < nativeTwoSideShapeLengthSum A hc W₀ β (T.cut o.val.val) L (sumLengthTest (r+1) L) X := by
  constructor
  · rintro ⟨r,hr,W,σ,hD,hNo,hLen⟩
    obtain ⟨p,⟨I⟩,_⟩ := exists_unique_catalogue A T hc X (β X) σ
    change (descriptor (B X) (hc g n X) (l X) (β X) σ).Isomorphism (T.cut p) at I
    let o : TwoSideOrbit T g n r := ⟨p,native_two_sided_of_isomorphism I hD⟩
    let L := nativeTwoSideMinCutoff T o u
    have hOrbit : r = 1 → ∀ c, 0 < (T.cut o.val).genus c := by
      intro he c
      obtain ⟨b,rfl⟩ := I.vertexEquiv.surjective c
      rw [I.genus_eq]
      exact hNo he b
    have hSum : (∑ i, (B X).curves.length (σ.val i)) ≤ L := by
      apply (le_nativeTwoSideMinCutoff_iff T o u _).2
      intro c
      obtain ⟨b,rfl⟩ := I.vertexEquiv.surjective c
      rw [←native_cut_open_area_eq_catalogue A hc W₀ β X σ I]
      exact hLen b
    let τ : Window (B X) r L := ⟨σ.val,σ.property.1,σ.property.2.1,σ.property.2.2.1,
      fun i => (Finset.single_le_sum (fun j _ => native_window_length_nonneg A hc W₀ X σ j)
        (Finset.mem_univ i)).trans hSum⟩
    cases r with
    | zero => omega
    | succ t =>
        refine ⟨t,⟨o,hOrbit⟩,?_⟩
        exact (native_shape_length_sum_pos_iff A hc W₀ β X (T.cut o.val) L).2 ⟨τ,⟨I⟩,hSum⟩
  · rintro ⟨r,o,h⟩
    let L := nativeTwoSideMinCutoff T o.val u
    change 0 < nativeTwoSideShapeLengthSum A hc W₀ β (T.cut o.val.val) L (sumLengthTest (r+1) L) X at h
    obtain ⟨σ,⟨I⟩,hSum⟩ := (native_shape_length_sum_pos_iff A hc W₀ β X (T.cut o.val.val) L).1 h
    refine ⟨r+1,Nat.succ_pos _,L,σ,native_two_sided_of_isomorphism I.symm o.val.property,?_,?_⟩
    · intro he c
      rw [←I.genus_eq]
      exact o.property he (I.vertexEquiv c)
    · intro c
      rw [native_cut_open_area_eq_catalogue A hc W₀ β X σ I c]
      exact (le_nativeTwoSideMinCutoff_iff T o.val u _).1 hSum (I.vertexEquiv c)

include T Slices in
/-- The original common-boundary event itself is Borel. It is identified
exactly with positive counts on the same physical WP space, using the smaller
actual area in each cut type. -/
theorem measurableSet_nativeCompetingCommonBoundaryEvent (hg : 3 ≤ g) (hn : 1 ≤ n)
    (hLabels : SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g n) β (show WP.Stable g n by unfold WP.Stable; omega))
    (u : ℝ) : MeasurableSet (nativeCompetingCommonBoundaryEvent A hc W₀ β u) := by
  let K (r : ℕ) := NativeAdmissibleTwoSideOrbit (g:=g) (n:=n) T (r+1)
  let C (r : ℕ) (o : K r) := nativeTwoSideShapeLengthSum A hc W₀ β (T.cut o.val.val)
    (nativeTwoSideMinCutoff T o.val u) (sumLengthTest (r+1) (nativeTwoSideMinCutoff T o.val u))
  have hExact : nativeCompetingCommonBoundaryEvent A hc W₀ β u =
      ⋃ (r : ℕ) (o : K r), {X | 0 < C r o X} := by
    ext X
    simpa only [Set.mem_iUnion,Set.mem_ofPred_eq,C,K] using
      native_competing_event_iff_positive_counts A hc T W₀ β u X
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  have h11 : (g,n) ≠ (1,1) := fun h => by have h' := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have h' := congrArg Prod.fst h; omega
  rw [hExact]
  refine MeasurableSet.iUnion (fun r => MeasurableSet.iUnion (fun o => ?_))
  let p := o.val.val
  let L := nativeTwoSideMinCutoff T o.val u
  have hShape := WP.V5.Stage1.TrueCutClassical.genuine_marked_length_cut A hc W₀ Slices β hs
    hLabels h11 h20 (r+1) (T.cut p) (T.cut_stable p) (T.cut_connected p) (T.cut_euler p) L
    (sumLengthTest (r+1) L) (sumLengthTest_measurable (r+1) L)
  exact measurableSet_lt measurable_const hShape.1

/-- The exact L.1 event can be read directly on the original source
surface: it has two connected open chambers, every full waist is in
both frontiers, and the same total length is compared with each physical
chamber area. The exceptional single planar cut is still omitted. -/
theorem mem_native_competing_common_boundary_event_iff_original_frontier
    (X : WP₀) (u : ℝ) :
    X ∈ nativeCompetingCommonBoundaryEvent A hc W₀ β u ↔
      ∃ r : ℕ, 0 < r ∧ ∃ W : ℝ, ∃ σ : Window (B X) r W,
        let κ := nativeTuple (B X) (hc g n X) (l X) σ
        let D := descriptor (B X) (hc g n X) (l X) (β X) σ
        let C := ConnectedComponents (WP.V5.Stage1.OriginalMarkedCut.sourceComplement
          (B X) (hc g n X) (l X) κ)
        (Nat.card C = 2 ∧ ∀ i : Fin r, ∀ c : C, (B X).curves.trace (σ.val i) ⊆
          frontier (originalSourceChamber (B X) (hc g n X) (l X) κ c)) ∧
        (r = 1 → ∀ c, 0 < D.genus c) ∧ ∀ c : C,
          (∑ i, (B X).curves.length (σ.val i)) ≤ u*((B X).surface.area
            (originalSourceChamber (B X) (hc g n X) (l X) κ c)).toReal := by
  unfold nativeCompetingCommonBoundaryEvent
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  apply exists_congr
  intro W
  apply exists_congr
  intro σ
  let : DiscreteTopology (l X).group := source_lift_discrete (B X).surface (l X)
  let : IsCancelSMul (l X).group ℍ := source_lift_free (B X).surface (l X)
  let κ := nativeTuple (B X) (hc g n X) (l X) σ
  let D := descriptor (B X) (hc g n X) (l X) (β X) σ
  let hi := nativeTuple_injective (B X) (hc g n X) (l X) σ
  let hs := nativeTuple_simple (B X) (hc g n X) (l X) σ
  let hd := nativeTuple_disjoint (B X) (hc g n X) (l X) σ
  let hf := source_lift_finite_area (B X).surface (hc g n X) (l X)
  let a := MarkedCut.componentEquiv (l X).group κ hi hs hd hf (β X)
  let e := WP.V5.Stage1.OriginalMarkedCut.componentEquiv (B X) (hc g n X) (l X) κ
  let E := a.symm.trans e
  have hCurve (i : Fin r) :
      WP.V5.Stage1.OriginalMarkedCut.sourceCurve (B X) (hc g n X) (l X) κ i = σ.val i := by
    simp only [WP.V5.Stage1.OriginalMarkedCut.sourceCurve,κ,nativeTuple,Equiv.symm_apply_apply]
  have hFront := original_source_two_side_iff_actual_frontier (B X) (hc g n X) (l X) κ hi hs hd (β X)
  simp_rw [hCurve] at hFront
  refine and_congr hFront (and_congr Iff.rfl ?_)
  have hArea (c : Fin D.components) : nativeCutOpenArea A hc W₀ β X σ c =
      ((B X).surface.area (originalSourceChamber (B X) (hc g n X) (l X) κ (E c))).toReal := by
    change _ = ((B X).surface.area (originalSourceChamber (B X) (hc g n X) (l X) κ
      (e (a.symm c)))).toReal
    rw [original_source_chamber_area]
    rfl
  constructor
  · intro h c
    obtain ⟨j,rfl⟩ := E.surjective c
    rw [←hArea]
    exact h j
  · intro h j
    rw [hArea]
    exact h (E j)

end WP.V5.CompetingCuts
