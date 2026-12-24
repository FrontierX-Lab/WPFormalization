import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ShortWaistPlanarity
import Papers.WP.Proof.Statements.V5.DenseGeometry.ScalarStatements
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSizeArea
import Papers.WP.Proof.RandomGeometry.GeneralPlanarTypeTailAsymptotics
import Papers.WP.Proof.Spectral.Supercritical.LogCuspBudget.BranchEuler
import Papers.WP.Proof.Spectral.Supercritical.OriginalCutPaths.Depth
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ComponentImages

/-! Literal L.2 logarithmic cap bounds with (17.4) cutoffs. -/
noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates
open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.EndpointCuts
open WP.V5.Stage1.LogCuspBudget WP.V5.Stage1.OriginalCutPaths WP.RandomGeometry.PlanarCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.V5.Stage1.LeafNeighborhood WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open Filter Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)

include T MI in
/-- On the original bounded-density WP surfaces the probability of a
δ-short cap with more than Cₘ log(Q+2) cusps tends to zero. -/
theorem actual_short_waist_logarithmic_cap_uniform_probability
    (M : ℝ) (hM : 0 < M) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n : ℕ → ℕ) (_hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
        (_hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M * g), ∀ C_M ≥ C₀,
      let K g := (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) C_M).2.2.1
      let δ g := (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) C_M).1
      Tendsto (fun g => (wpProbability G g (n g)).real
        (qOversizedCapEvent H g (n g) (K g) (δ g))) atTop (𝓝 0) := by
  obtain ⟨x₀,hx₀,hx⟩ := (super_compact_weight_tail P).1 M hM
  let ε₀ := 1-x₀/xCritical
  have hε₀ : 0 < ε₀ := sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx₀.2)
  refine ⟨4/ε₀,by positivity,?_⟩
  intro n hn hDensity C_M hC_M
  dsimp only
  let q g := primitivePlanarEffectiveScale g (n g)
  let δ g := (supercriticalCutoffs (q g) C_M).1
  let K g := (supercriticalCutoffs (q g) C_M).2.2.1
  let Bad g := qOversizedCapEvent H g (n g) (K g) (δ g)
  have hCM : 0 < C_M := (show 0 < 4/ε₀ by positivity).trans_le hC_M
  have hCM' := (div_le_iff₀ hε₀).mp hC_M
  have hQ := primitive_planar_scale_tendsto_atTop n hn
  have hδ : Tendsto δ atTop (𝓝 0) := by
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hQ).congr'
    exact Eventually.of_forall (fun g => by dsimp [δ,supercriticalCutoffs]; rw [neg_div])
  obtain ⟨A,C,hA,hC,hMean⟩ := qOversizedCap_count_mean_bound_effective_scale H T MI
  have hT := pants_fast_cusps_tendsto_atTop n hn
  have hlim := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
    (tendsto_atTop_add_const_right _ 2 hQ)).const_mul C
  rw [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ hlim
  filter_upwards [eventually_ge_atTop (2:ℕ),hT.eventually_ge_atTop 2,hDensity,
    primitive_planar_size_eventually n hT A,hQ.eventually_gt_atTop 0,
    hδ.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))]
    with g hg hn₂ hD hsize hq hδ₁
  have hδ₀ : 0 ≤ δ g := Real.rpow_nonneg hq.le _
  have hlog : 0 ≤ Real.log (q g+2) := Real.log_nonneg (by linarith)
  have hK : 0 ≤ K g := mul_nonneg hCM.le hlog
  have hEps : ε₀ ≤ denseEpsilon g (n g) := by
    unfold denseEpsilon ε₀
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (hx g (n g) hg (by omega) hD).2
      Analysis.xCritical_pos_parameter.le
  have hexp : Real.exp (-denseEpsilon g (n g)*K g/2) ≤ ((q g+2)^2)⁻¹ := by
    calc
      _ ≤ Real.exp (-(2*Real.log (q g+2))) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right hEps hCM.le
        have hge : 2 ≤ denseEpsilon g (n g)*C_M/2 := by linarith
        have hh := mul_le_mul_of_nonneg_right hge hlog
        change -denseEpsilon g (n g)*(C_M*Real.log (q g+2))/2 ≤ _
        linarith only [hh]
      _ = _ := by
        rw [show (2:ℝ)*Real.log (q g+2) = Real.log ((q g+2)^2) by rw [Real.log_pow]; norm_num,
          Real.exp_neg,Real.exp_log (by positivity)]
  have hδ₂ : (δ g)^2 ≤ 1 := by simpa using pow_le_pow_left₀ hδ₀ hδ₁.le 2
  have hnum : C*(q g*(δ g)^2*Real.exp (-denseEpsilon g (n g)*K g/2)) ≤ C*(q g+2)⁻¹ := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    calc
      _ ≤ ((q g+2)*1)*((q g+2)^2)⁻¹ :=
        mul_le_mul (mul_le_mul (by linarith) hδ₂ (sq_nonneg _) (by positivity)) hexp
          (Real.exp_pos _).le (by positivity)
      _ = _ := by field_simp
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((qOversizedCap_probability_le_mean H T MI hg (K g) (δ g)).trans
      (ENNReal.ofReal_le_ofReal ((hMean g (n g) hg hn₂ hsize (K g) (δ g)
        hK ⟨hδ₀,hδ₁.le⟩).trans hnum)))
  exact hreal.trans_eq (ENNReal.toReal_ofReal (by positivity))

include MI in
/-- On the original bounded-density WP surfaces the probability of a
δ-short cap with more than Cₘ log(Q+2) cusps tends to zero. -/
theorem actual_short_waist_logarithmic_cap_high_probability
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C_M ≥ C₀,
      let K g := (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) C_M).2.2.1
      let δ g := (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) C_M).1
      Tendsto (fun g => (wpProbability G g (n g)).real
        (qOversizedCapEvent H g (n g) (K g) (δ g))) atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀, hResult⟩ := actual_short_waist_logarithmic_cap_uniform_probability T MI M hM
  exact ⟨C₀, hC₀, hResult n hn hDensity⟩

include MI in
/-- On the same good WP surfaces, all actual δ-short curves form the
rooted cut tree of L.2 with its original genus, depth and area bounds. -/
theorem actual_short_waist_cut_tree_uniform_probability
    (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain) (C : CollarGeometry G H T)
    (M : ℝ) (hM : 0 < M) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n : ℕ → ℕ) (_hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
        (_hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M * g), ∀ C_M ≥ C₀,
      let K g := (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) C_M).2.2.1
      let δ g := (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) C_M).1
      ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
        (∀ g, MeasurableSet (Bad g)) ∧
        Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) ∧
        ∀ᶠ g in atTop, ∀ X ∉ Bad g,
          ∃ (r : ℕ) (f : Fin r → H.Primitive g (n g) X)
            (o : T.Orbit g (n g) r) (hf : T.orbitMem o X f)
            (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components)),
            let R := Cuts.cut o X f hf
            (∀ c, H.length c ≤ δ g ↔ c ∈ range f) ∧
            (graph (T.cut o)).IsTree ∧ ((R.piece root).model.genus = g) ∧
            (∀ j, j ≠ root → (R.piece j).model.genus = 0) ∧
            (∀ j, (T.cut o).IsSide j (side j) ∧ (T.cut o).SideGenus (side j) 0 ∧ root ∉ side j ∧
              H.planarSide (f j) = some ((T.cut o).cuspSet (side j)) ∧
              (((T.cut o).cuspSet (side j)).card:ℝ) ≤ K g) ∧
            (∀ j (p : (graph (T.cut o)).Walk root j), p.IsPath → (p.length:ℝ) ≤ K g) ∧
            (∀ j, (∑ c ∈ side j, (R.piece c).model.surface.area univ) ≤
              ENNReal.ofReal (2*Real.pi*K g)) ∧
            (∀ c, c ≠ root → (R.piece c).model.surface.area univ ≤ ENNReal.ofReal (2*Real.pi*K g)) ∧
            ∀ (l : SL2Lift (sourceDeck (A.model g (n g) X).surface)),
              let B := A.model g (n g) X
              let hc := AC.complete_domain g (n g) X
              let _ : DiscreteTopology l.group := source_lift_discrete B.surface l
              let _ : IsCancelSMul l.group ℍ := source_lift_free B.surface l
              let F := cutClasses B.surface hc B.curves l (physicalCut A X f)
              ∃ (p : Fin (T.cut o).components → ℍ),
                (∀ j, p j ∈ cutOpen l.group F) ∧
                (∀ j, sourceImage B hc l F (p j) = (R.piece j).point '' intrinsicInterior (R.piece j).model) := by
  obtain ⟨C₀,hC₀,hCaps⟩ := actual_short_waist_logarithmic_cap_uniform_probability T MI M hM
  refine ⟨C₀,hC₀,?_⟩
  intro n hn hDensity C_M hCM
  dsimp only
  let q g := primitivePlanarEffectiveScale g (n g)
  let δ g := (supercriticalCutoffs (q g) C_M).1
  let K g := (supercriticalCutoffs (q g) C_M).2.2.1
  let F g := qOversizedCapEvent H g (n g) (K g) (δ g)
  obtain ⟨_,_,E,hE,hElim,hplanar⟩ := actual_short_waist_planarity_high_probability T C MI n hn C_M
  have hFlim := hCaps n hn hDensity C_M hCM
  refine ⟨fun g => E g ∪ F g,fun g => (hE g).union (qOversizedCapEvent_measurable H _ _ _ _),?_,?_⟩
  · have h := hElim.add hFlim
    rw [add_zero] at h
    apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ h
    exact Eventually.of_forall (fun g => by
      let _ := wpProbability_isFinite G g (n g)
      exact measureReal_union_le _ _)
  have hQ := primitive_planar_scale_tendsto_atTop n hn
  have hδ : Tendsto δ atTop (𝓝 0) := by
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hQ).congr'
    exact Eventually.of_forall (fun g => by dsimp [δ,supercriticalCutoffs]; rw [neg_div])
  have hc : 0 < 2*Real.arsinh 1 := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr zero_lt_one)
  filter_upwards [hplanar,eventually_ge_atTop (1:ℕ),hδ.eventually (eventually_lt_nhds hc),
    hQ.eventually_gt_atTop 0] with g hg hgen hδsmall hq
  intro X hX
  have hXE : X ∉ E g := fun h => hX (Or.inl h)
  have hXF : X ∉ F g := fun h => hX (Or.inr h)
  have hK : 0 ≤ K g := mul_nonneg (hC₀.le.trans hCM) (Real.log_nonneg (by linarith))
  obtain ⟨r,f,o,hf,root,side,hfRange,hTree,hRoot,hOther,hSide,hArea,hPiece⟩ :=
    pruning_cut_has_bounded_branches A T AC Cuts C hgen X hδsmall hXF
  have hlabel (j : Fin r) : H.planarSide (f j) = some ((T.cut o).cuspSet (side j)) :=
    (T.planarSide_iff o X f hf hgen j _).mpr ⟨side j,(hSide j).1,(hSide j).2.1,rfl⟩
  have hbound (j : Fin r) : (((T.cut o).cuspSet (side j)).card:ℝ) ≤ K g := by
    apply le_of_not_gt
    intro h
    exact hXF ((mem_qOversizedCapEvent_iff H X (K g) (δ g)).mpr
      ⟨f j,(mem_pruningWaists.mp ((hfRange _).mpr (mem_range_self j))).1,_,hlabel j,h⟩)
  have hcard (j : Fin r) : ((side j).card:ℝ) ≤ K g := by
    have h := planar_side_vertex_budget (T.cut o) (T.cut_stable o) j (side j) (hSide j).1 (hSide j).2.1
    exact (show ((side j).card:ℝ) ≤ (((T.cut o).cuspSet (side j)).card:ℝ) by
      exact_mod_cast (show (side j).card ≤ ((T.cut o).cuspSet (side j)).card by omega)).trans (hbound j)
  refine ⟨r,f,o,hf,root,side,?_,hTree,hRoot,hOther,
    fun j => ⟨(hSide j).1,(hSide j).2.1,(hSide j).2.2,hlabel j,hbound j⟩,
    ?_,hArea,hPiece,?_⟩
  · intro c
    rw [←hfRange,mem_pruningWaists]
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    cases hP : H.planarSide c with
    | none => exact (hg.2 X hXE c h hP).elim
    | some S => exact ⟨S,rfl⟩
  · intro j p hp
    exact simple_root_path_length_bound (T.cut o) (fun j => ⟨side j,(hSide j).1⟩)
      root side (fun j => (hSide j).1) (fun j => (hSide j).2.2) (K g) hK hcard p hp
  · intro l
    choose p hp hImage using
      exists_original_component_native_image A T AC o X f hf l (Cuts.cut o X f hf)
    exact ⟨p,hp,hImage⟩

include MI in
/-- On the same good WP surfaces, all actual δ-short curves form the
rooted cut tree of L.2 with its original genus, depth and area bounds. -/
theorem actual_short_waist_cut_tree_high_probability
    (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain) (C : CollarGeometry G H T)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C_M ≥ C₀,
      let K g := (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) C_M).2.2.1
      let δ g := (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) C_M).1
      ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
        (∀ g, MeasurableSet (Bad g)) ∧
        Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) ∧
        ∀ᶠ g in atTop, ∀ X ∉ Bad g,
          ∃ (r : ℕ) (f : Fin r → H.Primitive g (n g) X)
            (o : T.Orbit g (n g) r) (hf : T.orbitMem o X f)
            (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components)),
            let R := Cuts.cut o X f hf
            (∀ c, H.length c ≤ δ g ↔ c ∈ range f) ∧
            (graph (T.cut o)).IsTree ∧ ((R.piece root).model.genus = g) ∧
            (∀ j, j ≠ root → (R.piece j).model.genus = 0) ∧
            (∀ j, (T.cut o).IsSide j (side j) ∧ (T.cut o).SideGenus (side j) 0 ∧ root ∉ side j ∧
              H.planarSide (f j) = some ((T.cut o).cuspSet (side j)) ∧
              (((T.cut o).cuspSet (side j)).card:ℝ) ≤ K g) ∧
            (∀ j (p : (graph (T.cut o)).Walk root j), p.IsPath → (p.length:ℝ) ≤ K g) ∧
            (∀ j, (∑ c ∈ side j, (R.piece c).model.surface.area univ) ≤
              ENNReal.ofReal (2*Real.pi*K g)) ∧
            (∀ c, c ≠ root → (R.piece c).model.surface.area univ ≤ ENNReal.ofReal (2*Real.pi*K g)) ∧
            ∀ (l : SL2Lift (sourceDeck (A.model g (n g) X).surface)),
              let B := A.model g (n g) X
              let hc := AC.complete_domain g (n g) X
              let _ : DiscreteTopology l.group := source_lift_discrete B.surface l
              let _ : IsCancelSMul l.group ℍ := source_lift_free B.surface l
              let F := cutClasses B.surface hc B.curves l (physicalCut A X f)
              ∃ (p : Fin (T.cut o).components → ℍ),
                (∀ j, p j ∈ cutOpen l.group F) ∧
                (∀ j, sourceImage B hc l F (p j) = (R.piece j).point '' intrinsicInterior (R.piece j).model) := by
  obtain ⟨C₀, hC₀, hResult⟩ := actual_short_waist_cut_tree_uniform_probability T MI A AC Cuts C M hM
  exact ⟨C₀, hC₀, hResult n hn hDensity⟩

end WP.V5.Stage1.SupercriticalActualRates
