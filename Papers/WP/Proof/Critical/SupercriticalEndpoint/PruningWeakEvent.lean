import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningWeakBounds

/-! Equation (Q.9) for the full weak form domain on the original Q.5 event. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

namespace WP.V5.Stage1.PruningCutTreeBasic

open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Task2.CriticalMoving
open WP.V5.DenseGeometry WP.V5.EndpointCuts WP.V5.EndpointWaists WP.RandomGeometry.PlanarCut
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

set_option maxHeartbeats 3000000 in
/-- On the same original pruning event, one set of physical collar slots
gives all three inequalities in (Q.9) for every finite-energy weak test.
The Q.5 piece gaps use the explicit finite-cut M.1 premise. -/
theorem pruning_q9_weak_continuum_from_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : SourceFiniteCutM1 A T AC)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hn : Tendsto (fun i => (ns i : ℝ) / gs i) atTop atTop)
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) :
    let L (g : ℕ) := Real.log ((ns g : ℝ) + 2)
    let b (g : ℕ) := (Real.sqrt (L g))⁻¹
    let δ (g : ℕ) := qPruningLength (ns g)
    let K (g : ℕ) := qWaistCutoff (gs g) (ns g) C₁
    let gamma (g : ℕ) := (c ^ 2 / (144 * C₁ ^ 2)) * (denseEpsilon (gs g) (ns g) ^ 2 / L g ^ 4)
    ∃ E : (g : ℕ) → Set (G.Moduli (gs g) (ns g) (fun _ => 0)),
      (∀ g, MeasurableSet (E g)) ∧ Tendsto (fun g => wpProbability G (gs g) (ns g) (E g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, gamma g ∈ Ioc 0 1 ∧
        ∀ X ∉ E g,
          ∃ (r : ℕ) (f : Fin r → H.Primitive (gs g) (ns g) X)
            (o : T.Orbit (gs g) (ns g) r) (ho : T.orbitMem o X f)
            (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components)),
            let R := Cuts.cut o X f ho
            (∀ ζ, ζ ∈ pruningWaists X (δ g) ↔ ζ ∈ range f) ∧
            (graph (T.cut o)).IsTree ∧
            (R.piece root).model.genus = gs g ∧
            (∀ v (p : (graph (T.cut o)).Walk root v), p.IsPath → (p.length : ℝ) ≤ C₀ * L g) ∧
            (∀ e, (T.cut o).IsSide e (side e) ∧ (T.cut o).SideGenus (side e) 0 ∧
              root ∉ side e) ∧
            (∀ e, (∑ j ∈ side e, (R.piece j).model.surface.area univ) ≤
              ENNReal.ofReal (2 * Real.pi * K g)) ∧
            ∀ (l : SL2Lift (sourceDeck (A.model (gs g) (ns g) X).surface)),
              let B := A.model (gs g) (ns g) X
              let hcomplete := AC.complete_domain (gs g) (ns g) X
              letI : DiscreteTopology l.group := source_lift_discrete B.surface l
              letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
              let F₀ := physicalCut A X f
              let F := cutClasses B.surface hcomplete B.curves l F₀
              let Q := IntrinsicULift.sourceFiniteCutPiece B hcomplete l F₀
                (physicalCut_simple A T AC o X f ho) (physicalCut_disjoint A T AC o X f ho)
              ∃ (p : Fin (T.cut o).components → ℍ) (hp : ∀ j, p j ∈ cutOpen l.group F),
                (∀ j, sourceImage B hcomplete l F (p j) = pruningPieceInterior R j) ∧
                (∀ j, originalNeumannVarianceGap (pieceGroup l.group F (p j))
                  (pieceDomain l.group F (p j))
                  (pieceDomain_interior_nonempty l.group F (p j) (hp j)) (gamma g)) ∧
                ∃ e : ∀ j, SameImageCompletionData (Q (p j) (hp j)) (R.piece j),
                  ∀ (u : OrbitSurface l.group → ℂ) (hu : MemLp u 2 (OrbitSurface.area l.group)),
                    weakEnergy l.group u < ⊤ →
                    OriginalWeakCutTreeBasicBounds A T AC Cuts o X f ho l p hp e
                      (b g) (gamma g) u hu := by
  let L (g : ℕ) := Real.log ((ns g : ℝ) + 2)
  let b (g : ℕ) := (Real.sqrt (L g))⁻¹
  obtain ⟨E, hE, hlim, hgood⟩ := pruning_neumann_gaps_from_finiteCut_m1
    A T AC Cuts C MI RG hm1 gs ns hg hn C₀ C₁ c hC₀ hC₁ hc hcδ
  have hNs : Tendsto (fun i => (ns i : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hn
    filter_upwards [hg.eventually_ge_atTop 1] with i hi
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hi)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ 2 hNs)
  have hb : Tendsto b atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp hL).inv_tendsto_atTop
  refine ⟨E, hE, hlim, ?_⟩
  filter_upwards [hgood, hL.eventually_gt_atTop 1,
    hb.eventually_lt_const (show 0 < (2 * Real.exp 1)⁻¹ by positivity)]
    with g hgoodg hLg hsmall
  refine ⟨hgoodg.1, ?_⟩
  intro X hX
  obtain ⟨r, f, o, ho, root, side, hfamily, htree, hroot, hdepth, hsides, hbranch, hNative⟩ :=
    hgoodg.2 X hX
  refine ⟨r, f, o, ho, root, side, hfamily, htree, hroot, hdepth, hsides, hbranch, ?_⟩
  intro l
  obtain ⟨p, hp, hY, hgap⟩ := hNative l
  refine ⟨p, hp, hY, hgap, ?_⟩
  have hL₀ : 0 < L g := zero_lt_one.trans hLg
  have hS₀ : 0 < Real.sqrt (L g) := Real.sqrt_pos.mpr hL₀
  have hδb : qPruningLength (ns g) < b g := by
    change (L g)⁻¹ < (Real.sqrt (L g))⁻¹
    exact inv_strictAnti₀ hS₀ (Real.sqrt_lt_self_iff.mpr hLg)
  have hshort (i : Fin r) : H.length (f i) < b g :=
    (mem_pruningWaists.mp ((hfamily (f i)).mpr (mem_range_self i))).1.trans_lt hδb
  let : DiscreteTopology l.group := source_lift_discrete (A.model (gs g) (ns g) X).surface l
  let : IsCancelSMul l.group ℍ := source_lift_free (A.model (gs g) (ns g) X).surface l
  exact original_q8_on_weak_for_cut A T AC Cuts o X f ho l p hp hY (b g)
    (inv_pos.mpr hS₀) hshort hsmall.le
    (ActualOperator.closedDifferentialGraph_singleValued l.group) _ hgoodg.1.1 hgoodg.1.2 hgap

end WP.V5.Stage1.PruningCutTreeBasic
