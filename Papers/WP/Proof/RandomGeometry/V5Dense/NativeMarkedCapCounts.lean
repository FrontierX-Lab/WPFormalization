import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningMarkedCapPointMeasure
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreMixedLaw

/-! Exact marked rectangle counts of the same actual native point measure. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

open Filter Set MeasureTheory
open scoped NNReal ENNReal UpperHalfPlane MatrixGroups Classical Topology BigOperators
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking WP.Probability WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.PruningCapScoreComparison
open WP.V5.EndpointWaists WP.V5.DenseGeometry

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (X : G.Moduli g n (fun _=>0)) (R : ℝ) (U : Set ℝ)

local notation "B" => A.model g n X
local notation "Caps" => NativeScoreCapCandidates A hc T β X R U
local notation "len" c:max => (B).curves.length ((c).2.2.val.val 0)
local notation "cusps" c:max => ((c).1.val+2)

private def nativeScorePrefixCatalog (t : ℝ) (M : Set ℝ) : Finset Caps :=
  Finset.univ.filter (fun c => capMark g n (cusps c) ∈ M ∧
    len c ≤ capScoreRadius P g n (cusps c) t)

private theorem mem_nativeScorePrefixCatalog (t : ℝ) (M : Set ℝ) (c : Caps) :
    c ∈ nativeScorePrefixCatalog A hc T β X R U t M ↔
      capMark g n (cusps c) ∈ M ∧ len c ≤ capScoreRadius P g n (cusps c) t := by
  simp only [nativeScorePrefixCatalog,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem native_cap_radius_mono (hg : 1 ≤ g) (hn : 2 ≤ n) (j : ℕ)
    {s t : ℝ} (h : s ≤ t) :
    capScoreRadius P g n (j+2) s ≤ capScoreRadius P g n (j+2) t :=
  (capScore_le_iff_length_le P hg hn (by omega) t _).mp
    (((capScore_le_iff_length_le P hg hn (by omega) s _).mpr le_rfl).trans h)

private def nativeScorePrefixCatalogEquiv (hg : 1 ≤ g) (hn : 2 ≤ n)
    (t : ℝ) (M : Set ℝ) (ht : t ≤ R) (hM : M ⊆ U) :
    ↥(nativeScorePrefixCatalog A hc T β X R U t M) ≃ NativeScoreCapCandidates A hc T β X t M := by
  have hIdx (j : ℕ) (S : Set ℝ) :
      j ∈ capScoreMarkIndices g n S ↔ j ∈ Finset.range (n-1) ∧ capMark g n (j+2) ∈ S := by
    simp only [capScoreMarkIndices,Finset.mem_filter]
  let F := nativeScorePrefixCatalog A hc T β X R U t M
  let Pick (c : ↥F) : NativeScoreCapCandidates A hc T β X t M := by
    have h := (Finset.mem_filter.mp c.property).2
    let j : ↥(capScoreMarkIndices g n M) := ⟨c.val.1.val,
      (hIdx _ _).2 ⟨((hIdx _ _).1 c.val.1.property).1,h.1⟩⟩
    exact ⟨j,nativePlanarWaistRewindow A hc T β X (j.val+2) c.val.2 h.2⟩
  let Lift (c : NativeScoreCapCandidates A hc T β X t M) : ↥F := by
    have hIndex := (hIdx _ _).1 c.1.property
    let j : ↥(capScoreMarkIndices g n U) := ⟨c.1.val,(hIdx _ _).2 ⟨hIndex.1,hM hIndex.2⟩⟩
    have hLen : len c ≤ capScoreRadius P g n (j.val+2) R :=
      (c.2.2.val.property.2.2.2 0).trans (native_cap_radius_mono (P:=P) hg hn j.val ht)
    let q : Caps := ⟨j,nativePlanarWaistRewindow A hc T β X (j.val+2) c.2 hLen⟩
    exact ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hIndex.2,c.2.2.val.property.2.2.2 0⟩⟩
  refine ⟨Pick,Lift,fun c => ?_,fun c => ?_⟩
  · apply Subtype.ext
    apply native_score_cap_waist_injective A hc T β hg X R U
    rfl
  · apply native_score_cap_waist_injective A hc T β hg X t M
    rfl

private theorem native_marked_cap_prefix_eq_catalog (hg : 1 ≤ g) (hn : 2 ≤ n)
    (t : ℝ≥0) (M : Set ℝ) (ht : (t:ℝ) ≤ R) (hM : M ⊆ U) (hMeas : MeasurableSet M) :
    (nativeMarkedCapPoint A hc T β X).toMeasure (Iic t ×ˢ (Subtype.val ⁻¹' M)) =
      ((nativeScorePrefixCatalog A hc T β X R U t M).card:ℝ≥0∞) := by
  rw [nativeMarkedCapPoint_prefix_mass A hc T β hg hn X t M hMeas]
  rw [←Fintype.card_congr (nativeScorePrefixCatalogEquiv A hc T β X R U hg hn t M ht hM),
    Fintype.card_coe]

/-- The measure of a score-mark rectangle is its exact native count
on every master observation band containing that rectangle. -/
theorem nativeMarkedCapPoint_rectangle_count (hg : 1 ≤ g) (hn : 2 ≤ n) {d : ℕ}
    (B₀ : ℝ) (s t : Fin d → ℝ≥0) (a b : Fin d → ℝ) (i : Fin d)
    (hst : s i ≤ t i) (hR : (t i:ℝ) ≤ R) (hM : Ioc (a i) (b i) ⊆ Ioc 0 B₀) :
    (nativeMarkedCapPoint A hc T β X).toMeasure
        (Ioc (s i) (t i) ×ˢ (Subtype.val ⁻¹' Ioc (a i) (b i))) =
      (nativeScoreRectangleCount A hc T β R 0 B₀
        (fun j => (s j:ℝ)) (fun j => (t j:ℝ)) a b X i:ℝ≥0∞) := by
  let M := Ioc (a i) (b i)
  let A₁ : Set (Ioi (0:ℝ)) := Subtype.val ⁻¹' M
  let C₀ := nativeScorePrefixCatalog A hc T β X R (Ioc 0 B₀) (s i) M
  let C₁ := nativeScorePrefixCatalog A hc T β X R (Ioc 0 B₀) (t i) M
  let μ := (nativeMarkedCapPoint A hc T β X).toMeasure
  let F := nativeScoreRectangleCatalog A hc T β R 0 B₀
    (fun j => (s j:ℝ)) (fun j => (t j:ℝ)) a b X i
  have hstR := NNReal.coe_le_coe.mpr hst
  have hC : C₀ ⊆ C₁ := by
    intro c hc₀
    obtain ⟨hMark,hLength⟩ :=
      (mem_nativeScorePrefixCatalog A hc T β X R (Ioc 0 B₀) (s i) M c).mp hc₀
    exact (mem_nativeScorePrefixCatalog A hc T β X R (Ioc 0 B₀) (t i) M c).mpr
      ⟨hMark,hLength.trans (native_cap_radius_mono (P:=P) hg hn c.1.val hstR)⟩
  have hFS : F = C₁ \ C₀ := by
    ext c
    simp only [F,C₁,C₀,nativeScoreRectangleCatalog,Finset.mem_sdiff,mem_nativeScorePrefixCatalog,
      Finset.mem_filter,Finset.mem_univ,true_and,capRectangleNativeLengthTests]
    by_cases hm : capMark g n (cusps c) ∈ Ioc (a i) (b i)
    · simp only [M,hm,ite_true,true_and,not_le,mem_Ioc,and_comm]
    · simp only [M,hm,ite_false,mem_empty_iff_false,false_and]
  have hCount : F.card+C₀.card = C₁.card :=
    by rw [hFS]; exact Finset.card_sdiff_add_card_eq_card hC
  have h₀ : μ (Iic (s i) ×ˢ A₁) = (C₀.card:ℝ≥0∞) :=
    native_marked_cap_prefix_eq_catalog A hc T β X R (Ioc 0 B₀) hg hn (s i) M
      (hstR.trans hR) hM measurableSet_Ioc
  have h₁ : μ (Iic (t i) ×ˢ A₁) = (C₁.card:ℝ≥0∞) :=
    native_marked_cap_prefix_eq_catalog A hc T β X R (Ioc 0 B₀) hg hn (t i) M hR hM measurableSet_Ioc
  have hDis : Disjoint (Iic (s i) ×ˢ A₁) (Ioc (s i) (t i) ×ˢ A₁) := by
    apply Disjoint.set_prod_left
    exact Set.disjoint_left.mpr (fun _ hx hy => hy.1.not_ge hx)
  have hUnion : (Iic (s i) ×ˢ A₁) ∪ (Ioc (s i) (t i) ×ˢ A₁) = Iic (t i) ×ˢ A₁ := by
    rw [←union_prod,Iic_union_Ioc_eq_Iic hst]
  have hA₁ : MeasurableSet A₁ := measurableSet_Ioc.preimage measurable_subtype_coe
  change μ (Ioc (s i) (t i) ×ˢ A₁) = (F.card:ℝ≥0∞)
  apply (ENNReal.add_right_inj (ENNReal.natCast_lt_top C₀.card).ne).mp
  calc
    _ = μ (Iic (t i) ×ˢ A₁) := by
      rw [←h₀,←measure_union hDis (measurableSet_Ioc.prod hA₁),hUnion]
    _ = (C₁.card:ℝ≥0∞) := h₁
    _ = _ := by rw [←Nat.cast_add,Nat.add_comm C₀.card F.card,hCount]

/-- The marked process and each rectangle readout use the same
certified coherent lift and the same original physical waists. -/
theorem nativeMarkedCapPoint_rectangle_count_of_wp_lift
    {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
    (labels : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenAmbientWPLift W₀ g n Y).group)
    (hg : 1 ≤ g) (hn : 2 ≤ n) {d : ℕ}
    (B₀ : ℝ) (s t : Fin d → ℝ≥0) (a b : Fin d → ℝ) (i : Fin d)
    (hst : s i ≤ t i) (hR : (t i:ℝ) ≤ R) (hM : Ioc (a i) (b i) ⊆ Ioc 0 B₀) :
    (nativeMarkedCapPointAtLift A hc T X (chosenAmbientWPLift W₀ g n X) (labels X)).toMeasure
        (Ioc (s i) (t i) ×ˢ (Subtype.val ⁻¹' Ioc (a i) (b i))) =
      (nativeScoreRectangleCountAtLift A hc T R 0 B₀ (fun j => (s j:ℝ)) (fun j => (t j:ℝ))
        a b X (chosenAmbientWPLift W₀ g n X) (labels X) i:ℝ≥0∞) :=
  nativeMarkedCapPoint_rectangle_count A hc T labels X R hg hn B₀ s t a b i hst hR hM

end WP.V5.DenseCapCount
