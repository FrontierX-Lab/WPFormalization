import Papers.WP.Proof.Spectral.Supercritical.ActualRates.NativeShortWaistPlanarity
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.NativeOversizedCaps
import Papers.WP.Proof.Spectral.Supercritical.OriginalCutPaths.Depth
import Papers.WP.Proof.Geometry.ActualOrderedCoarseSingleton
import Papers.WP.Proof.Geometry.ShortPrimitiveDisjoint
import Papers.WP.Proof.Geometry.OriginalMarkedCut.SourceBudgets
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeGenus
import Papers.WP.Proof.Spectral.Supercritical.LogCuspBudget.BranchEuler
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRoot

/-! The complete short-waist tree and its branch budgets on the original
physical cuts in Lemma L.2. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

open Set Filter MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups Classical BigOperators Topology
universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates
open WP WP.External WP.Critical WP.RandomGeometry WP.RandomGeometry.PlanarCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicThin WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.RawFibre
open WP.V5.Stage1.LogCuspBudget
open WP.V5.Stage1.OriginalCutPaths

/-- The finite window of every original primitive of length at most the
short cutoff. Simplicity and disjointness come from the actual axes. -/
private theorem complete_native_short_window (B : BorderedGeometry.{u,v})
    (hB : B.surface.domain = univ) (δ : ℝ) (hδ : δ < 2*epsilon) :
    ∃ r : ℕ, ∃ σ : Window B r δ, ∀ γ : B.curves.Primitive, B.curves.length γ ≤ δ ↔ γ ∈ range σ.val := by
  let F := B.curves.short δ
  let e := (Fintype.equivFin {a // a ∈ F}).symm
  let f := fun i => (e i).val
  have hLen (i) : B.curves.length (f i) ≤ δ := (B.curves.mem_short δ _).mp (e i).property
  let l := chosenSourceLift B.surface
  let : DiscreteTopology l.group := chosenSourceLift_discrete B.surface
  let : IsCancelSMul l.group ℍ := chosenSourceLift_free B.surface
  let E := primitiveEquiv B.surface hB B.curves l
  have hShort (i) : Classes.length l.group (E (f i)) < 2*epsilon := by
    rw [primitiveEquiv_length]
    exact (hLen i).trans_lt hδ
  have hInj : Function.Injective f := fun i j he => e.injective (Subtype.ext he)
  have hSimple (i) : SimpleTrace B (f i) := by
    apply (PrimitiveTransport.primitiveEquiv_simpleTrace_iff B hB l (f i)).mpr
    apply raw_short_axis_injOn l.group
    simpa only [Classes.length,epsilon,show (2:ℝ)*(1/4)=1/2 by norm_num] using hShort i
  have hDisjoint (i j) (ij : i ≠ j) : Disjoint (B.curves.trace (f i)) (B.curves.trace (f j)) := by
    apply (PrimitiveTransport.primitiveEquiv_disjoint_iff B.surface hB B.curves l (f i) (f j)).mp
    exact short_classes_traces_disjoint l.group _ _ (hShort i) (hShort j) (E.injective.ne (hInj.ne ij))
  refine ⟨_,⟨f,hInj,hSimple,hDisjoint,hLen⟩,?_⟩
  intro γ
  constructor
  · intro hγ
    let q : ↥F := ⟨γ,(B.curves.mem_short δ _).mpr hγ⟩
    exact ⟨e.symm q,congrArg Subtype.val (e.apply_symm_apply q)⟩
  · rintro ⟨i,rfl⟩
    exact hLen i

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "B" => A.model g n X
local notation "l" => chosenSourceLift (BorderedGeometry.surface B)
local notation "β" => sourceCuspEquiv W₀ g n hs X
local instance : DiscreteTopology (l).group := chosenSourceLift_discrete (B).surface
local instance : IsCancelSMul (l).group ℍ := chosenSourceLift_free (B).surface

/-- The complete original short cut and the geometric tree conclusions
of Lemma L.2, with the exact depth and physical area bounds. -/
def OriginalShortCutTreeGeometry (K δ : ℝ) : Prop :=
    ∃ r : ℕ, ∃ σ : Window B r δ,
      let D := descriptor B (hc g n X) l β σ
      let Q := piece B (hc g n X) l β σ
      (∀ γ : (B).curves.Primitive, (B).curves.length γ ≤ δ ↔ γ ∈ range σ.val) ∧
      ∃ root : Fin D.components, ∃ side : Fin r → Finset (Fin D.components),
        (graph D).IsTree ∧ (Q root).model.genus = g ∧
        (∀ c, c ≠ root → (Q c).model.genus = 0) ∧
        (∀ i, D.IsSide i (side i) ∧ D.SideGenus (side i) 0 ∧ root ∉ side i ∧
          ((D.cuspSet (side i)).card:ℝ) ≤ K) ∧
        (∀ c (p : (graph D).Walk root c), p.IsPath → (p.length:ℝ) ≤ K) ∧
        (∀ i, ∑ c ∈ side i, (Q c).model.surface.area univ ≤ ENNReal.ofReal (2*Real.pi*K)) ∧
        ∀ c, c ≠ root → (Q c).model.surface.area univ ≤ ENNReal.ofReal (2*Real.pi*K)

/-- On one original surface outside the literal two short-waist bad events,
cut every short waist. The actual rooted tree has the original genus,
its nonroot chambers are planar, and its paths and physical branch areas
obey the original bounds. -/
theorem original_native_short_cut_tree
    (hg : 1 ≤ g) (K δ : ℝ) (hK : 0 ≤ K) (hδ : δ < 2*epsilon)
    (hPlanar : X ∉ originalNonplanarShortWaistEvent A hc W₀ hs δ)
    (hCap : X ∉ nativeOversizedCapEvent A hc W₀ hs K δ) :
    OriginalShortCutTreeGeometry A hc W₀ hs X K δ := by
  unfold OriginalShortCutTreeGeometry
  obtain ⟨r,σ,hFull⟩ := complete_native_short_window B (hc g n X) δ hδ
  let D := descriptor B (hc g n X) l β σ
  let Q := piece B (hc g n X) l β σ
  let κ := nativeTuple B (hc g n X) l σ
  let hi := nativeTuple_injective B (hc g n X) l σ
  let hsimple := nativeTuple_simple B (hc g n X) l σ
  let hdis := nativeTuple_disjoint B (hc g n X) l σ
  let hf := source_lift_finite_area (B).surface (hc g n X) l
  let hc₀ := descriptor_connected B (hc g n X) l β σ
  have hStable (a : Fin D.components) : WP.Stable (D.genus a) (D.boundaryCount a) :=
    WP.V5.Stage1.OriginalMarkedCut.cut_stable B (hc g n X) l κ hi hsimple hdis β a
  have he : (∑ c, D.genus c)+r+1=g+D.components := by
    have he := WP.V5.Stage1.OriginalMarkedCut.cut_euler B (hc g n X) l κ hi hsimple hdis β
      (A.topology g n X).2 (A.cusped g n X)
    rw [(A.topology g n X).1] at he
    exact he
  have hSides (i : Fin r) : ∃ S, D.PlanarSide i S ∧ (S.card:ℝ) ≤ K := by
    let ι := MarkedCut.keepOnlyIndex i
    let τ : Window B 1 δ := ⟨σ.val ∘ ι,σ.property.1.comp ι.injective,
      fun j => σ.property.2.1 (ι j),
      fun j k hjk => σ.property.2.2.1 (ι j) (ι k) (ι.injective.ne hjk),
      fun j => σ.property.2.2.2 (ι j)⟩
    let D₁ := descriptor B (hc g n X) l β τ
    have hP : ∃ S : Finset (Fin n), D₁.PlanarSide 0 S := by
      by_contra h
      exact hPlanar ⟨τ,h⟩
    obtain ⟨S,hS⟩ := hP
    refine ⟨S, (MarkedCut.native_singleton_planar_side_iff (l).group κ hi hsimple hdis hf β i S).2 hS, ?_⟩
    by_contra! h
    exact hCap ⟨τ,S,hS,h⟩
  have hEachSide (i : Fin r) : ∃ U, D.IsSide i U ∧ D.SideGenus U 0 ∧ ((D.cuspSet U).card:ℝ) ≤ K := by
    obtain ⟨S,⟨U,hU,hG,rfl⟩,hK⟩ := hSides i
    exact ⟨U,hU,hG,hK⟩
  choose side hside hgen hsize using hEachSide
  have hcuts (i : Fin r) : ∃ U, D.IsSide i U := ⟨side i,hside i⟩
  obtain ⟨root,hrootGenus,hother⟩ := exists_unique_genus_root D hg hc₀ he
    (fun i => ⟨side i,hside i,hgen i⟩)
  have hroot (i : Fin r) : root ∉ side i := by
    intro h
    have hz := planar_side_genus_zero D hc₀ hcuts i (side i) (hside i) (hgen i) root h
    exact (Nat.ne_of_gt hg) (hrootGenus.symm.trans hz)
  have hCard (i : Fin r) : ((side i).card:ℝ) ≤ K := by
    have h := planar_side_vertex_budget D hStable i (side i) (hside i) (hgen i)
    have hle : (side i).card ≤ (D.cuspSet (side i)).card := by omega
    exact (show ((side i).card:ℝ) ≤ _ by exact_mod_cast hle).trans (hsize i)
  have hΓ (a : Fin D.components) : (Q a).model.genus = D.genus a :=
    WP.V5.Stage1.OriginalMarkedCut.pieceAt_genus B (hc g n X) l κ hi hsimple hdis β a
  let area (a : Fin D.components) := (Q a).model.surface.area univ
  let χ (a : Fin D.components) := 2*(D.genus a:ℝ)+(D.boundaryCount a:ℝ)-2
  have hArea (a : Fin D.components) : (area a).toReal = 2*Real.pi*χ a :=
    WP.V5.Stage1.OriginalMarkedCut.sourceArea_eq B (hc g n X) l κ hi hsimple hdis β a
  have hBranch (i : Fin r) : ∑ c ∈ side i, area c ≤ ENNReal.ofReal (2*Real.pi*K) := by
    have hF (a : Fin D.components) : area a = ENNReal.ofReal (2*Real.pi*χ a) := by
      rw [←hArea,ENNReal.ofReal_toReal (Q a).model.surface.finite_area]
    have hNonneg (a : Fin D.components) : 0 ≤ 2*Real.pi*χ a := hArea a ▸ ENNReal.toReal_nonneg
    simp_rw [hF]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun a _ => hNonneg a),←Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hEq := planar_side_euler_cost D i (side i) (hside i) (hgen i)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hEq
    change ∑ a ∈ side i, χ a = _ at hEq
    rw [hEq]
    linarith only [hsize i]
  refine ⟨r,σ,hFull,root,side,graph_isTree D hc₀ hcuts,(hΓ root).trans hrootGenus,
     fun c h => (hΓ c).trans (hother c h),fun i => ⟨hside i,hgen i,hroot i,hsize i⟩,
     fun _ p h => simple_root_path_length_bound D hcuts root side hside hroot K hK hCard p h,
     hBranch,?_⟩
  intro c hc
  obtain ⟨i,⟨_,hci⟩,_⟩ := WP.V5.EndpointCuts.root_branch_partition D hc₀ root c side hside hroot hc.symm
  exact (Finset.single_le_sum (f:=area) (fun _ _ => bot_le) hci).trans (hBranch i)

open WP.V5.DenseGeometry

variable (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (Slices : ClassicalBorderedSlices W₀)

include T MI Slices in
/-- On one original measurable WP event of probability tending to one,
all short curves cut the actual surface into the genus root and planar
branches with the depth and area bounds of Lemma L.2. -/
theorem original_native_short_cut_tree_high_probability
    (ns : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (ns g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (ns g:ℝ) ≤ M*g) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C_M ≥ C₀,
      let K j := (supercriticalCutoffs (primitivePlanarEffectiveScale j (ns j)) C_M).2.2.1
      let δ j := (supercriticalCutoffs (primitivePlanarEffectiveScale j (ns j)) C_M).1
      ∃ Bad : (j : ℕ) → Set (G.Moduli j (ns j) (fun _ => 0)),
        (∀ j, MeasurableSet (Bad j)) ∧
        Tendsto (fun j => (wpProbability G j (ns j)).real (Bad j)) atTop (𝓝 0) ∧
        ∀ᶠ j in atTop, ∀ (st : WP.Stable j (ns j)), ∀ Y ∉ Bad j,
          OriginalShortCutTreeGeometry A hc W₀ st Y (K j) (δ j) := by
  obtain ⟨C₀,hC₀,hCap⟩ := original_native_short_cap_logarithmic_budget_high_probability
    A hc T MI W₀ Slices ns hn M hM hDensity
  refine ⟨C₀,hC₀,?_⟩
  intro C_M hCM K δ
  obtain ⟨D,hD,E,hEM,hEL,hE⟩ :=
    original_native_short_waist_planarity_high_probability A hc T MI W₀ Slices ns hn C_M
  obtain ⟨F,hFM,hFL,hF⟩ := hCap C_M hCM
  let Bad (j : ℕ) := E j ∪ F j
  have hLim := hEL.add hFL
  rw [add_zero] at hLim
  refine ⟨Bad,fun j => (hEM j).union (hFM j),?_,?_⟩
  · exact squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg))
      (Eventually.of_forall (fun j => by
        let _ := wpProbability_isFinite G j (ns j)
        exact measureReal_union_le _ _)) hLim
  · have hQ := primitive_planar_scale_tendsto_atTop ns hn
    have hδ : Tendsto δ atTop (𝓝 0) := by
      apply ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hQ).congr'
      exact Eventually.of_forall (fun j => by dsimp [δ,supercriticalCutoffs]; rw [neg_div])
    have hSmall : 0 < 2*epsilon := by norm_num [epsilon]
    filter_upwards [hE,hF,eventually_ge_atTop (1:ℕ),hQ.eventually_gt_atTop 0,
      hδ.eventually (eventually_lt_nhds hSmall)] with j hEj hFj hj hq hδj
    intro st Y hY
    have hK : 0 ≤ K j := mul_nonneg (hC₀.le.trans hCM) (Real.log_nonneg (by linarith))
    apply original_native_short_cut_tree A hc W₀ st Y hj (K j) (δ j) hK hδj
    · rw [← hEj.2 st]
      exact fun h => hY (Or.inl h)
    · rw [← hFj st]
      exact fun h => hY (Or.inr h)

end WP.V5.Stage1.SupercriticalActualRates
