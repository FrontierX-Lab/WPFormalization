import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningGoodRootLaw
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedRootMass
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedCentralComponent
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ComponentImages

/-! The Q.2 pruning layout and the Q.6 budget on one original WP event. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators _root_.Topology

namespace WP.V5.Stage1.PruningRetainedGoodEvent

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.NativeRetainedStar WP.V5.Stage1.LeafNeighborhood
open WP.V5.EndpointCuts WP.V5.EndpointWaists

theorem eventually_pruning_trim_bounds (n : ℕ → ℕ) (hn : DenseGrowth n) :
    ∀ᶠ g in atTop, let b := (Real.sqrt (Real.log ((n g : ℝ) + 2)))⁻¹
      0 ≤ b ∧ b ≤ (2 * Real.exp 1)⁻¹ ∧ b ≤ Real.pi / 3 ∧
        qPruningLength (n g) ≤ b / 4 ∧ qPruningLength (n g) < 2 * Real.arsinh 1 := by
  let L (g : ℕ) := Real.log ((n g : ℝ) + 2)
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 2
        (tendsto_natCast_atTop_atTop.comp (WP.V5.DenseShifts.dense_cusps_tendsto n hn)))
  have hB : Tendsto (fun g => (Real.sqrt (L g))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hL).inv_tendsto_atTop
  have hδ : Tendsto (fun g => qPruningLength (n g)) atTop (𝓝 0) :=
    hL.inv_tendsto_atTop
  have hw : 0 < 2 * Real.arsinh 1 := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr one_pos)
  filter_upwards [hL.eventually_ge_atTop (16 : ℝ),
    hB.eventually_lt_const (show 0 < (2 * Real.exp 1)⁻¹ by positivity),
    hB.eventually_lt_const (by positivity : 0 < Real.pi / 3),
    hδ.eventually_lt_const hw] with g hlarge hb hc hd
  have hLpos : 0 < L g := (by norm_num : (0 : ℝ) < 16).trans_le hlarge
  have hs : 0 < Real.sqrt (L g) := Real.sqrt_pos.mpr hLpos
  have hs4 : 4 ≤ Real.sqrt (L g) := Real.le_sqrt_of_sq_le (by norm_num; exact hlarge)
  have hprod : 4 * Real.sqrt (L g) ≤ L g := by
    rw [← Real.sq_sqrt hLpos.le]
    simpa [pow_two] using mul_le_mul_of_nonneg_right hs4 hs.le
  refine ⟨(inv_pos.mpr hs).le, hb.le, hc.le, ?_, hd⟩
  change (L g)⁻¹ ≤ (Real.sqrt (L g))⁻¹ / 4
  rw [show (Real.sqrt (L g))⁻¹ / 4 = (4 * Real.sqrt (L g))⁻¹ by field_simp [hs.ne']]
  simpa only [one_div] using (one_div_le_one_div_of_le (by positivity) hprod)

/-- On one original WP event, the complete ordered pruning cut, branch and
depth bounds, and Q.6 area and non-nesting conclusions hold for the very
same physical retained edges in every original SL lift. Their actual
high-edge contraction is a star whose central component keeps half the
total trimmed area. -/
theorem pruning_retained_budget_high_probability
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) :
    let L (g : ℕ) := Real.log ((n g : ℝ) + 2)
    let K (g : ℕ) := qWaistCutoff g (n g) C₁
    let δ (g : ℕ) := qPruningLength (n g)
    let b (g : ℕ) := (Real.sqrt (L g))⁻¹
    let τ (g : ℕ) := L g ^ 2 / denseS P g (n g)
    ∃ B : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (B g)) ∧
      Tendsto (fun g => wpProbability G g (n g) (B g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, ∀ X ∉ B g,
        ∃ (r : ℕ) (f : Fin r → H.Primitive g (n g) X)
          (o : T.Orbit g (n g) r) (ho : T.orbitMem o X f)
          (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components)),
          let R := Cuts.cut o X f ho
          (∀ γ, γ ∈ pruningWaists X (δ g) ↔ γ ∈ range f) ∧
          (WP.RandomGeometry.PlanarCut.graph (T.cut o)).IsTree ∧
          (R.piece root).model.genus = g ∧
          (∀ v (p : (WP.RandomGeometry.PlanarCut.graph (T.cut o)).Walk root v),
            p.IsPath → (p.length : ℝ) ≤ C₀ * L g) ∧
          (∀ e, (T.cut o).IsSide e (side e) ∧ (T.cut o).SideGenus (side e) 0 ∧ root ∉ side e ∧
            H.planarSide (f e) = some ((T.cut o).cuspSet (side e))) ∧
          (∀ e, (∑ j ∈ side e, (R.piece j).model.surface.area univ) ≤
            ENNReal.ofReal (2 * Real.pi * K g)) ∧
          ∀ l : SL2Lift (sourceDeck (A.model g (n g) X).surface),
            let M := A.model g (n g) X
            let hcomplete := AC.complete_domain g (n g) X
            letI : DiscreteTopology l.group := source_lift_discrete M.surface l
            letI : IsCancelSMul l.group ℍ := source_lift_free M.surface l
            let F := cutClasses M.surface hcomplete M.curves l (physicalCut A X f)
            let U := actualTrimmedAmbient l.group F (b g)
            ∃ p : Fin (T.cut o).components → ℍ,
              (∀ j, p j ∈ cutOpen l.group F) ∧
              (∀ j, sourceImage M hcomplete l F (p j) =
                (R.piece j).point '' intrinsicInterior (R.piece j).model) ∧
              let E := retainedSourceEdges A T AC o X f l p side U (b g) (τ g)
              let A₀ := ∑ j ∈ centralHighVertices (T.cut o) E root,
                (ConvexDomain.canonicalArea (pieceGroup l.group F (p j))
                  (pieceDomain l.group F (p j))
                  ((closedPieceAmbientMap l.group F (p j)) ⁻¹' U)).toReal
              (∀ e ∈ E, ∀ f ∈ E, ¬ side e ⊂ side f) ∧
              (∑ e ∈ E, nativeSideMass A T AC o X f l p (side e) univ) ≤
                (OrbitSurface.area l.group U).toReal / 2 ∧
              (OrbitSurface.area l.group U).toReal / 2 ≤
                nativeRetainedRootMass A T AC o X f l p side (b g) (τ g) ∧
              contractedRetainedGraph (T.cut o) E = SimpleGraph.starGraph
                ((highCutGraph (T.cut o) E).connectedComponentMk root) ∧
              A₀ = nativeRetainedRootMass A T AC o X f l p side (b g) (τ g) ∧
              (OrbitSurface.area l.group U).toReal / 2 ≤ A₀ := by
  classical
  dsimp only
  let L (g : ℕ) := Real.log ((n g : ℝ) + 2)
  let b (g : ℕ) := (Real.sqrt (L g))⁻¹
  let τ (g : ℕ) := L g ^ 2 / denseS P g (n g)
  let B (g : ℕ) := retainedBudgetBadEvent T g (n g) (τ g) (qPruningLength (n g))
  obtain ⟨E, hE, hlimE, h_layout⟩ :=
    pruning_root_and_branch_bounds_high_probability A T AC Cuts C MI RG
      (fun g => g) n tendsto_id hn C₀ C₁ c hC₀ hC₁ hc hcδ
  have hlimB : Tendsto (fun g => wpProbability G g (n g) (B g)) atTop (𝓝 0) :=
    persistence_retained_budget_bad_event_tendsto_zero T MI n hn hw
  have hlim := hlimE.add hlimB
  rw [add_zero] at hlim
  refine ⟨fun g => E g ∪ B g,
    fun g => (hE g).union (retained_budget_bad_event_measurable T MI g (n g) _ _), ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall (fun _ => zero_le))
    exact Eventually.of_forall (fun _ => measure_union_le _ _)
  filter_upwards [h_layout, eventually_pruning_trim_bounds n hn, eventually_ge_atTop 17]
    with g hgLayout htrim hg
  intro X hX
  have hbad : X ∉ B g := fun h => hX (Or.inr h)
  obtain ⟨r, f, o, ho, root, side, hfamily, htree, hroot, hdepth, hside, harea, _, _⟩ :=
    hgLayout X (fun h => hX (Or.inl h))
  have hg1 : 1 ≤ g := by omega
  have hlen (e : Fin r) : H.length (f e) ≤ qPruningLength (n g) :=
    (mem_pruningWaists.mp ((hfamily _).mpr (mem_range_self _))).1
  have hlabel (e : Fin r) : H.planarSide (f e) = some ((T.cut o).cuspSet (side e)) :=
    (T.planarSide_iff o X f ho hg1 e _).mpr ⟨side e, (hside e).1, (hside e).2.1, rfl⟩
  refine ⟨r, f, o, ho, root, side, hfamily, htree, hroot, hdepth, ?_, harea, ?_⟩
  · intro e
    exact ⟨(hside e).1, (hside e).2.1, (hside e).2.2, hlabel e⟩
  intro l
  let M := A.model g (n g) X
  let _ : DiscreteTopology l.group := source_lift_discrete M.surface l
  let _ : IsCancelSMul l.group ℍ := source_lift_free M.surface l
  choose p hp himage using fun j => exists_original_component_native_image A T AC o X f ho l
    (Cuts.cut o X f ho) j
  obtain ⟨hb, hsmall, hbπ, hδ, hcollar⟩ := htrim
  have hS e := (hside e).1
  have hgen e := (hside e).2.1
  obtain ⟨hnest, hmass⟩ := actual_retained_sides_incomparable_and_area_le_half T A AC Cuts
    o X f ho l C hg p hp himage side (b g) (τ g) _ hb hsmall hbπ hδ hcollar hlen
    hS hgen hlabel hbad
  have hrootMass := native_retained_root_mass_ge_half_of_not_mem A T AC Cuts
    o X f ho l hg1 p hp himage side (b g) (τ g) _ hb hsmall hbπ hδ hlen hS hgen hlabel hbad
  let F := cutClasses M.surface (AC.complete_domain g (n g) X) M.curves l (physicalCut A X f)
  let U := actualTrimmedAmbient l.group F (b g)
  let E := retainedSourceEdges A T AC o X f l p side U (b g) (τ g)
  have hStar := (contractedRetainedGraph_star (T.cut o) side E (T.cut_connected o) hS root
    (fun e _ => (hside e).2.2) hnest).1
  have hbound : ∀ c ∈ F, Classes.length l.group c < b g := by
    intro c hc
    obtain ⟨gamma, hgamma, rfl⟩ := Finset.mem_map.mp hc
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hgamma
    simp only [Equiv.toEmbedding_apply]
    rw [CoherentLift.primitiveEquiv_length, A.length_eq]
    linarith [H.length_pos (f e), hlen e]
  have hCentral := native_retained_central_component_mass_eq A T AC Cuts o X f ho l
    p hp himage side root (b g) (τ g) hbound hS (fun e => (hside e).2.2) hnest
  exact ⟨p, hp, himage, hnest, hmass, hrootMass, hStar, hCentral, hCentral.symm ▸ hrootMass⟩

end WP.V5.Stage1.PruningRetainedGoodEvent
