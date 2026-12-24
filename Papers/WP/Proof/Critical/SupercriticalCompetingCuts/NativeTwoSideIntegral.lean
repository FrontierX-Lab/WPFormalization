import Papers.WP.Proof.Local.ActualSourceCuspLabels
import Papers.WP.Proof.Geometry.ActualOrderedCoarseGenus
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.SourceBranches
import Papers.WP.Proof.Critical.TrueCutExpectation.KernelComparison
import Papers.WP.Proof.Local.PositiveGenusCutCount.Subset

/-! The actual native common-boundary cut catalogue in (L.1), with
physical reordering and the original total-length simplex law. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups Classical BigOperators
universe u v w z

namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation
open WP.V5.SourceCuspLabels

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n r : ℕ}
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group)
  (X : G.Moduli g n (fun _ => 0))
local notation "B" => A.model g n X
local notation "l" => chosenAmbientWPLift W₀ g n X
local instance : DiscreteTopology (l).group := source_lift_discrete (B).surface l
local instance : IsCancelSMul (l).group ℍ := source_lift_free (B).surface l

/-- The ordered physical shape sum on the coherent lift of the original
WP sample, with the caller's original cusp numbering. -/
def nativeTwoSideShapeLengthSum {k : ℕ} (D : MulticurveCutData n k) (L : ℝ)
    (F : (Fin k → ℝ) → ℝ≥0∞) (Y : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑' σ : Window (A.model g n Y) k L,
    if Nonempty ((descriptor (A.model g n Y) (hc g n Y)
      (chosenAmbientWPLift W₀ g n Y) (β Y) σ).Isomorphism D)
    then F (fun i => (A.model g n Y).curves.length (σ.val i)) else 0

private theorem native_dipole_reorder (o : T.Orbit g n r) (hD : TwoSide (T.cut o))
    {L : ℝ} (σ : Window B r L)
    (I : (descriptor B (hc g n X) l (β X) σ).Isomorphism (T.cut o))
    (e : Equiv.Perm (Fin r)) :
    ∃ τ : Window B r L,
      τ.val = σ.val ∘ e ∧
      Nonempty ((descriptor B (hc g n X) l (β X) τ).Isomorphism (T.cut o)) := by
  let τ : Window B r L := ⟨σ.val ∘ e, σ.property.1.comp e.injective,
    fun i => σ.property.2.1 (e i),
    fun i j hij => σ.property.2.2.1 (e i) (e j) (e.injective.ne hij),
    fun i => σ.property.2.2.2 (e i)⟩
  let D := descriptor B (hc g n X) l (β X) σ
  have hσ : TwoSide D := by
    refine ⟨?_,?_⟩
    · simpa only [Fintype.card_fin,hD.1] using Fintype.card_congr I.vertexEquiv
    · intro j h
      have he := congrArg I.vertexEquiv h
      change I.vertexEquiv (D.edgeVertex (j,0)) = I.vertexEquiv (D.edgeVertex (j,1)) at he
      rw [I.edge_eq,I.edge_eq] at he
      cases hb : I.flip j
      · exact hD.2 j (by simpa only [hb,Bool.false_eq_true,↓reduceIte] using he)
      · simp only [hb,↓reduceIte,show (0:Fin 2).rev=1 by decide,show (1:Fin 2).rev=0 by decide] at he
        exact hD.2 j he.symm
  let R : D.Gluing e.toEmbedding (descriptor B (hc g n X) l (β X) τ) :=
    MarkedCut.nativeOrderedCutGluing (l).group (nativeTuple B (hc g n X) l σ)
      (nativeTuple_injective B (hc g n X) l σ)
      (nativeTuple_simple B (hc g n X) l σ) (nativeTuple_disjoint B (hc g n X) l σ)
      (source_lift_finite_area (B).surface (hc g n X) l) (β X) e.toEmbedding
  let h := full_reindex_twoSide_isomorphism e R hσ
  exact ⟨τ,rfl,⟨h.symm.trans I⟩⟩

private def nativeDipoleTuple (o : T.Orbit g n r) (L : ℝ)
    (f : Fin r → (B).curves.Primitive) : Prop :=
  ∃ σ : Window B r L, σ.val = f ∧
    Nonempty ((descriptor B (hc g n X) l (β X) σ).Isomorphism (T.cut o)) ∧
    (∑ i, (B).curves.length (f i)) ≤ L

/-- Unordered actual common boundaries in a fixed original cut topology.
The physical primitive curves and the original total length are tested on
one native WP sample. -/
def nativeUnorderedTwoSideCount (o : T.Orbit g n r) (L : ℝ) : ℝ≥0∞ :=
  ∑' _ : UnorderedWitness (nativeDipoleTuple A hc T W₀ β X o L), 1

/-- The original unordered count has exactly the reciprocal factorial of
the actual ordered cut count. Reordering preserves the same physical
components, cusp labels, genera and geometric lengths. -/
theorem native_unordered_two_side_count_eq (o : T.Orbit g n r) (hD : TwoSide (T.cut o)) (L : ℝ) :
    nativeUnorderedTwoSideCount A hc T W₀ β X o L =
      (r.factorial:ℝ≥0∞)⁻¹ * nativeTwoSideShapeLengthSum A hc W₀ β (T.cut o) L (sumLengthTest r L) X := by
  let p := nativeDipoleTuple A hc T W₀ β X o L
  have hi (f : Fin r → (B).curves.Primitive) (hf : p f) : Function.Injective f := by
    obtain ⟨σ,rfl,_,_⟩ := hf
    exact σ.property.1
  have hp (f : Fin r → (B).curves.Primitive) (hf : p f)
      (e : Equiv.Perm (Fin r)) : p (fun i => f (e i)) := by
    obtain ⟨σ,rfl,⟨I⟩,hLen⟩ := hf
    obtain ⟨τ,hτ,hIso⟩ := native_dipole_reorder A hc T W₀ β X o hD σ I e
    exact ⟨τ,hτ,hIso,(Equiv.sum_comp e (fun i => (B).curves.length (σ.val i))).trans_le hLen⟩
  unfold nativeUnorderedTwoSideCount
  rw [unordered_count_eq_factorial_inverse p hi hp]
  congr 1
  let Q : Set (Window B r L) :=
    {σ | Nonempty ((descriptor B (hc g n X) l (β X) σ).Isomorphism (T.cut o)) ∧
      (∑ i, (B).curves.length (σ.val i)) ≤ L}
  let eqv : ↥Q ≃ Subtype p := Equiv.ofBijective
    (fun s => ⟨s.val.val,s.val,rfl,s.property⟩) (by
      constructor
      · intro a b hab
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun v : Subtype p => v.val) hab
      · rintro ⟨f,σ,hσ,hi,hL⟩
        exact ⟨⟨σ,hi,hσ.symm ▸ hL⟩,Subtype.ext hσ⟩)
  calc
    _ = ∑' s : ↥Q, (1 : ℝ≥0∞) := (eqv.tsum_eq (fun _ => 1)).symm
    _ = ∑' σ : Window B r L, Q.indicator (fun _ => (1 : ℝ≥0∞)) σ := tsum_subtype Q (fun _ : Window B r L => (1:ℝ≥0∞))
    _ = _ := by
      unfold nativeTwoSideShapeLengthSum
      apply tsum_congr
      intro σ
      simp only [Q,indicator_apply,mem_ofPred_eq,sumLengthTest]
      split_ifs <;> simp_all

variable (Slices : ClassicalBorderedSlices W₀)

include Slices in
/-- The expected unordered native cut count obeys the (L.1) length
simplex bound on the original WP space. -/
theorem native_unordered_two_side_integral_bound
    (hg : 3 ≤ g) (hn : 1 ≤ n)
    (hLabels : SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g n) β (show WP.Stable g n by unfold WP.Stable; omega))
    (hr : 1 ≤ r) (o : T.Orbit g n r) (hD : TwoSide (T.cut o))
    (L : ℝ) (hL : 0 ≤ L) :
    let C (Y : G.Moduli g n (fun _ => 0)) := nativeUnorderedTwoSideCount A hc T W₀ β Y o L
    Measurable C ∧ (∫⁻ Y, C Y ∂wpProbability G g n) ≤
      (r.factorial:ℝ≥0∞)⁻¹ * (ENNReal.ofReal (volumeModel P g n))⁻¹ *
        ENNReal.ofReal (cutCuspVolume P (T.cut o)*Real.exp L*L^(2*r)/((2*r).factorial:ℝ)) := by
  intro C
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  have h11 : (g,n) ≠ (1,1) := fun h => by have h' := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have h' := congrArg Prod.fst h; omega
  let F := sumLengthTest r L
  let V (x : Fin r → ℝ) := ENNReal.ofReal ((T.cut o).volumeProduct G x)
  have hShape := WP.V5.Stage1.TrueCutClassical.genuine_marked_length_cut A hc W₀ Slices β hs
    hLabels h11 h20 r (T.cut o) (T.cut_stable o) (T.cut_connected o) (T.cut_euler o) L F
    (sumLengthTest_measurable r L)
  change Measurable (nativeTwoSideShapeLengthSum A hc W₀ β (T.cut o) L F) ∧
    (∫⁻ Y, nativeTwoSideShapeLengthSum A hc W₀ β (T.cut o) L F Y
      ∂G.wpMeasure g n (fun _ => 0)) = _ at hShape
  have hm : C = fun Y => (r.factorial:ℝ≥0∞)⁻¹ * nativeTwoSideShapeLengthSum A hc W₀ β (T.cut o) L F Y :=
    funext fun Y => native_unordered_two_side_count_eq A hc T W₀ β Y o hD L
  have hC : Measurable C := by rw [hm]; exact measurable_const.mul hShape.1
  refine ⟨hC,?_⟩
  have hKernel :
      (∫⁻ x : Fin r → ℝ in {x | ∀ e,0 < x e ∧ x e ≤ L}, F x*V x*∏ e,ENNReal.ofReal (x e)) =
      ∫⁻ x : Fin r → ℝ in {x | ∀ e,0 ≤ x e}, F x*V x*∏ e,ENNReal.ofReal (x e) := by
    rw [positive_box_kernel_eq r L (fun x => F x*V x)]
    apply lintegral_congr_ae
    have hCone : MeasurableSet {x : Fin r → ℝ | ∀ e,0 ≤ x e} := by
      change MeasurableSet (Ici (fun _ : Fin r => (0:ℝ)))
      exact measurableSet_Ici
    filter_upwards [ae_restrict_mem hCone] with x hx
    change ∀ e, 0 ≤ x e at hx
    by_cases h : (∑ e,x e) ≤ L
    · have hBox : x ∈ cutLengthBox r L :=
        ⟨hx,fun e => (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ e)).trans h⟩
      simp [cutLengthTest,hBox]
    · simp [F,sumLengthTest,h]
  have hMass : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal (volumeModel P g n) := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ hs (by simp))).symm
  have hB (v : Fin (T.cut o).components) : 1 ≤ (T.cut o).boundaryCount v :=
    CutGraphData.boundaryCount_pos (T.cut o) hr (T.cut_connected o) v
  rw [hm,lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero]),wpProbability,lintegral_smul_measure,
    hMass,hShape.2,smul_eq_mul]
  change _ * (_ * ((T.coefficient o) * (∫⁻ x : Fin r → ℝ in {x | ∀ e,0 < x e ∧ x e ≤ L},
    F x*V x*∏ e,ENNReal.ofReal (x e)))) ≤ _
  rw [hKernel]
  rw [mul_assoc ((r.factorial:ℝ≥0∞)⁻¹) ((ENNReal.ofReal (volumeModel P g n))⁻¹)]
  apply mul_le_mul' le_rfl
  apply mul_le_mul' le_rfl
  exact ((mul_le_mul' (cut_orbit_coefficient_le_one T o) le_rfl).trans_eq (one_mul _)).trans
    (actual_cut_simplex_integral_upper G (T.cut o) (T.cut_stable o) hB hr L hL)

include Slices in
/-- Formula (L.1) for the original native planar common-boundary
catalogue, summed over all labelled cusp allocations at fixed rank. -/
theorem native_planar_two_side_rank_integral_bound
    (hg : 3 ≤ g) (hn : 1 ≤ n)
    (hLabels : SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g n) β (show WP.Stable g n by unfold WP.Stable; omega))
    (hr : 2 ≤ r) (hrg : 2*r ≤ g) (u : ℝ) (hu : 0 ≤ u) :
    let hr₀ : 0 < r := by omega
    let K := {o : TwoSideOrbit T g n r // (twoSideAllocation T hr₀ o).1.val = 0}
    let C (Y : G.Moduli g n (fun _ => 0)) := ∑ o : K, nativeUnorderedTwoSideCount A hc T W₀ β Y o.val.val
      (2*Real.pi*u*orbitFirstComplexity T hr₀ o.val)
    Measurable C ∧ (∫⁻ Y, C Y ∂wpProbability G g n) ≤ ENNReal.ofReal (planarIntegralBound P g n r u) := by
  intro hr₀ K C
  let L (o : K) := 2*Real.pi*u*orbitFirstComplexity T hr₀ o.val
  let F (o : K) (Y : G.Moduli g n (fun _ => 0)) := nativeUnorderedTwoSideCount A hc T W₀ β Y o.val.val (L o)
  have hLaw (o : K) := native_unordered_two_side_integral_bound A hc T W₀ β Slices hg hn hLabels
    (by omega) o.val.val o.val.property (L o) (by dsimp only [L]; positivity)
  let alloc (o : K) := twoSideAllocation T hr₀ o.val
  let weight := planarAllocationWeight P g n r u
  have hNonneg (a : Fin (g+1) × (Fin n → Fin 2)) : 0 ≤ weight a := by
    unfold weight planarAllocationWeight
    split_ifs
    · exact allocationIntegralTerm_nonneg P g n _ _ r _ hn (by omega) u
    · exact le_rfl
  have hBound (o : K) : (∫⁻ Y, F o Y ∂wpProbability G g n) ≤ ENNReal.ofReal (weight (alloc o)) := by
    have hS := orbit_allocations_stable T hr₀ o.val
    have hP : (alloc o).1.val = 0 := o.property
    change Stable (alloc o).1.val (cutCuspHistogram (alloc o).2 0+r) at hS
    rw [hP] at hS
    have hSt : 3 ≤ cutCuspHistogram (alloc o).2 0+r := by unfold Stable at hS; omega
    have hi := (hLaw o).2.trans_eq (twoSide_simplex_bound_eq_allocation T hg hn hr₀ o.val u)
    change _ ≤ ENNReal.ofReal (allocationIntegralTerm P g n (alloc o).1.val
      (g+1-r-(alloc o).1.val) r (cutCuspHistogram (alloc o).2 0) u) at hi
    simp only [weight,planarAllocationWeight,hP,hSt,and_self,ite_true]
    rw [hP,show g+1-r-0=g-r+1 by omega] at hi
    exact hi
  have hSum : (∑ o : K, weight (alloc o)) ≤ planarIntegralBound P g n r u := by
    rw [←planar_allocation_sum P g n r u]
    have hi : Function.Injective alloc := (twoSideAllocation_injective T hr₀).comp Subtype.val_injective
    rw [←Finset.sum_image hi.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hNonneg a)
  refine ⟨Finset.measurable_sum _ (fun o _ => (hLaw o).1),?_⟩
  change (∫⁻ Y, ∑ o : K, F o Y ∂wpProbability G g n) ≤ _
  rw [lintegral_finsetSum _ (fun o _ => (hLaw o).1)]
  calc
    _ ≤ ∑ o : K, ENNReal.ofReal (weight (alloc o)) := Finset.sum_le_sum (fun o _ => hBound o)
    _ = ENNReal.ofReal (∑ o : K, weight (alloc o)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun o _ => hNonneg (alloc o))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hSum

include Slices in
/-- The positive-genus branch of L.1 uses the same actual unordered
common boundaries and its exact ordered cusp allocations. -/
theorem native_positive_two_side_rank_integral_bound
    (hg : 3 ≤ g) (hn : 1 ≤ n)
    (hLabels : SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g n) β (show WP.Stable g n by unfold WP.Stable; omega))
    (hr : 0 < r) (u : ℝ) (hu : 0 ≤ u) :
    let K := {o : TwoSideOrbit T g n r // 1 ≤ (twoSideAllocation T hr o).1.val}
    let C (Y : G.Moduli g n (fun _ => 0)) := ∑ o : K, nativeUnorderedTwoSideCount A hc T W₀ β Y o.val.val
      (2*Real.pi*u*orbitFirstComplexity T hr o.val)
    Measurable C ∧ (∫⁻ Y, C Y ∂wpProbability G g n) ≤ ENNReal.ofReal (positiveRankIntegralBound P g n r u) := by
  intro K C
  let L (o : K) := 2*Real.pi*u*orbitFirstComplexity T hr o.val
  let F (o : K) (Y : G.Moduli g n (fun _ => 0)) := nativeUnorderedTwoSideCount A hc T W₀ β Y o.val.val (L o)
  have hLaw (o : K) := native_unordered_two_side_integral_bound A hc T W₀ β Slices hg hn hLabels
    hr o.val.val o.val.property (L o) (by dsimp only [L]; positivity)
  let alloc (o : K) := twoSideAllocation T hr o.val
  let weight := positiveAllocationWeight P g n r u
  have hNonneg (a : Fin (g+1) × (Fin n → Fin 2)) : 0 ≤ weight a := by
    unfold weight positiveAllocationWeight
    split_ifs
    · exact allocationIntegralTerm_nonneg P g n _ _ r _ hn hr u
    · exact le_rfl
  have hBound (o : K) : (∫⁻ Y, F o Y ∂wpProbability G g n) ≤ ENNReal.ofReal (weight (alloc o)) := by
    let R := orderedOrbitRealization T hr o.val
    have he := orderedOrbit_euler T hr o.val
    have hle := orderedTwoSide_genus_le (T.cut o.val.val) hr o.val.property
    have hi : 1 ≤ R.genus 0 := o.property
    change R.genus 0 ≤ R.genus 1 at hle
    change R.genus 0 + R.genus 1 + r = g + 1 at he
    have hj : R.genus 1 = g+1-r-R.genus 0 := by omega
    have hc : complexity (R.genus 0) r ≤ complexity (R.genus 1) r := by unfold complexity; omega
    have hGuard : 1 ≤ (alloc o).1.val ∧ 1 ≤ g+1-r-(alloc o).1.val ∧
        (alloc o).1.val+(g+1-r-(alloc o).1.val)+r=g+1 ∧
        complexity (alloc o).1.val r ≤ complexity (g+1-r-(alloc o).1.val) r := by
      change 1 ≤ R.genus 0 ∧ 1 ≤ g+1-r-R.genus 0 ∧ R.genus 0+(g+1-r-R.genus 0)+r=g+1 ∧
        complexity (R.genus 0) r ≤ complexity (g+1-r-R.genus 0) r
      rw [←hj]
      exact ⟨hi,hi.trans hle,he,hc⟩
    simp only [weight,positiveAllocationWeight,hGuard]
    exact (hLaw o).2.trans_eq (twoSide_simplex_bound_eq_allocation T hg hn hr o.val u)
  have hSum : (∑ o : K, weight (alloc o)) ≤ positiveRankIntegralBound P g n r u := by
    rw [←positive_allocation_sum P g n r u]
    have hi : Function.Injective alloc := (twoSideAllocation_injective T hr).comp Subtype.val_injective
    rw [←Finset.sum_image hi.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hNonneg a)
  refine ⟨Finset.measurable_sum _ (fun o _ => (hLaw o).1),?_⟩
  change (∫⁻ Y, ∑ o : K, F o Y ∂wpProbability G g n) ≤ _
  rw [lintegral_finsetSum _ (fun o _ => (hLaw o).1)]
  calc
    _ ≤ ∑ o : K, ENNReal.ofReal (weight (alloc o)) := Finset.sum_le_sum (fun o _ => hBound o)
    _ = ENNReal.ofReal (∑ o : K, weight (alloc o)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun o _ => hNonneg (alloc o))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hSum

/-- An actual native cut contributes one physical unordered boundary. -/
theorem native_unordered_two_side_one_le_of_window (o : T.Orbit g n r)
    (L : ℝ) (σ : Window B r L)
    (hI : Nonempty ((descriptor B (hc g n X) l (β X) σ).Isomorphism (T.cut o)))
    (hL : (∑ i, (B).curves.length (σ.val i)) ≤ L) :
    1 ≤ nativeUnorderedTwoSideCount A hc T W₀ β X o L := by
  let f := σ.val
  let s : UnorderedWitness (nativeDipoleTuple A hc T W₀ β X o L) :=
    ⟨Finset.univ.image f,f,⟨σ,rfl,hI,hL⟩,rfl⟩
  exact ENNReal.le_tsum (f:=fun _ : UnorderedWitness (nativeDipoleTuple A hc T W₀ β X o L) => 1) s

end WP.V5.CompetingCuts
