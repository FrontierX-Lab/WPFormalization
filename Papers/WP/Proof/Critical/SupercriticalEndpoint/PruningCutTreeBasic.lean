import Papers.WP.Proof.Spectral.Supercritical.ActualLowSpaceJ.RawMap
import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeBoundarySlots.Source
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningM1Gap

/-! The three local Q.8 estimates for smooth tests on the same actual cut,
and their use on the full original low spectral window in Q.9. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Stage1.PruningCutTreeBasic

open Set MeasureTheory WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.ActualNativeCoreTrace
open WP.V5.Stage1.ActualWeightedCoreTrace WP.V5.Stage1.OriginalNativeBoundarySlots
open WP.V5.Stage1.ActualTreeMass WP.V5.Stage1.OriginalCollarEnergy WP.V5.Spectral.RawLowSpace
open scoped UpperHalfPlane MatrixGroups ENNReal

section Pointwise

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance basicDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance basicFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀

/-- The three Q.8 inequalities, with the actual piece means, outer angular
averages, trimmed areas, and full collar conductances. For the smooth inputs
here, the closed form is the literal hyperbolic Dirichlet integral. -/
def OriginalCutTreeBasicBounds
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (e : ∀ c, SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b gamma : ℝ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (f : OrbitSurface l.group → ℂ) (hf : ActualPDE.IsSmoothSquareIntegrable l.group f) : Prop :=
  let E := (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hf.2.toLp f)).toReal
  let m := fun c => (nativeMaskedMeasure A T AC o X κ l p b c).real univ
  let a := ambientCoreMeanMap A T AC o X κ l p hp b (hf.2.toLp f)
  let u := originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b f
  let K := fun i => conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b)
  ‖hf.2.toLp f‖ ^ 2 ≤ (1 + 4 * b) * (∑ c, m c * ‖a c‖ ^ 2) + (52 / gamma) * E ∧
  (∑ s : Fin k × Fin 2, ‖u s - a ((T.cut o).edgeVertex s)‖ ^ 2) ≤
    (10 / (b * gamma)) * E ∧
  (∑ i : Fin k, K i * ‖u (i, 0) - u (i, 1)‖ ^ 2) ≤ E

set_option maxHeartbeats 1500000 in
-- All three applications use the same original boundary-slot identification.
/-- Q.8 for all smooth finite-energy tests on these actual quotients.
The incidence witness is constructed once for the cut, uniformly in the test.
The quantitative hypotheses here concern only the collars and the piece gaps. -/
theorem original_q8_on_smooth
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (b : ℝ) (hb0 : 0 < b) (hb : ∀ i, H.length (κ i) < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (gamma : ℝ) (hgamma : 0 < gamma) (hgamma1 : gamma ≤ 1)
    (hgap : ∀ c, originalNeumannVarianceGap (pieceGroup l.group F (p c))
      (pieceDomain l.group F (p c)) (pieceDomain_interior_nonempty l.group F (p c) (hp c)) gamma) :
    ∃ e : ∀ c, SameImageCompletionData (Q (p c) (hp c)) (R c),
      ∀ (f : OrbitSurface l.group → ℂ) (hf : ActualPDE.IsSmoothSquareIntegrable l.group f),
        WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hf.2.toLp f) < ⊤ →
        OriginalCutTreeBasicBounds A T AC Cuts o X κ hκ l p hp e b gamma hG f hf := by
  obtain ⟨e⟩ := same_caller_native_completions A T AC Cuts o X κ hκ l p hp hY
  refine ⟨e, fun f hf hE => ?_⟩
  unfold OriginalCutTreeBasicBounds
  dsimp only
  refine ⟨actual_original_tree_mass_bound A T AC Cuts o X κ hκ l p hp hY e
    b hb0.le hb hsmall hG gamma hgamma hgamma1 hgap f hf hE, ?_,
    original_physical_collar_energy_real A T AC Cuts o X κ hκ l p hp hY e
      b hb hsmall hG f hf hE⟩
  have ht := global_original_endpoint_trace_real A T AC Cuts o X κ hκ l p hp hY e
    b hb0.le hb hsmall hG gamma hgamma hgap f hf hE
  let E := (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hf.2.toLp f)).toReal
  have hc₁ : 2 * (4 / gamma + 1) ≤ 10 / gamma := by
    apply (le_div_iff₀ hgamma).mpr
    field_simp
    linarith
  have htrace := ht.trans (mul_le_mul_of_nonneg_right hc₁ (show 0 ≤ E from ENNReal.toReal_nonneg))
  have hscale : (10 / gamma) * E / b = (10 / (b * gamma)) * E := by ring
  rw [← hscale]
  exact (le_div_iff₀ hb0).mpr (by simpa only [mul_comm] using htrace)

/-- Q.9 on the full original low spectral window, including its constant
mode. Each window vector has its original smooth representative and the
finite-energy condition follows from its proved Rayleigh estimate. -/
theorem original_q9_on_raw_low_window
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (b : ℝ) (hb0 : 0 < b) (hb : ∀ i, H.length (κ i) < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (gamma : ℝ) (hgamma : 0 < gamma) (hgamma1 : gamma ≤ 1)
    (hgap : ∀ c, originalNeumannVarianceGap (pieceGroup l.group F (p c))
      (pieceDomain l.group F (p c)) (pieceDomain_interior_nonempty l.group F (p c) (hp c)) gamma) :
    letI : IsFiniteMeasure (ActualPDE.surfaceArea l.group) :=
      ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area (B).surface hc l)⟩
    ∃ e : ∀ c, SameImageCompletionData (Q (p c) (hp c)) (R c),
      ∀ (Λ : ℝ), 0 ≤ Λ → ∀ f : rawWindow l.group hG Λ,
        OriginalCutTreeBasicBounds A T AC Cuts o X κ hκ l p hp e b gamma hG
          f.val (rawWindow_smooth l.group hG Λ f) := by
  let : IsFiniteMeasure (ActualPDE.surfaceArea l.group) :=
    ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area (B).surface hc l)⟩
  obtain ⟨e, h⟩ := original_q8_on_smooth A T AC Cuts o X κ hκ l p hp hY b hb0 hb hsmall
    hG gamma hgamma hgamma1 hgap
  refine ⟨e, fun Λ hΛ f => h f.val (rawWindow_smooth l.group hG Λ f) ?_⟩
  exact (WP.V5.Stage1.ActualLowSpaceJ.raw_complete_energy_bound
    (A := A) (X := X) (l := l) hG Λ hΛ f).1

end Pointwise

open Filter WP.V5.DenseGeometry WP.V5.EndpointCuts WP.V5.EndpointWaists
open WP.Spectral.RelativeGeodesic WP.RandomGeometry.PlanarCut
open scoped _root_.Topology

set_option maxHeartbeats 3000000 in
-- The simultaneous bounds use each lift of the same Q.5 cut on the same sample.
/-- Under the explicit pointwise M.1 premise, the original Q.5 event also
gives the three Q.9 bounds on its entire original low spectral window.
The cutoff and the piece gap have the scales in the revised paper. -/
theorem pruning_q9_raw_low_window_from_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
        B.curves l F₀ (physicalCut_simple A T AC o X f ho)
      let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
        B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx)
    (ns : ℕ → ℕ) (hn : DenseGrowth ns)
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) :
    let L (g : ℕ) := Real.log ((ns g : ℝ) + 2)
    let b (g : ℕ) := (Real.sqrt (L g))⁻¹
    let δ (g : ℕ) := qPruningLength (ns g)
    let K (g : ℕ) := qWaistCutoff g (ns g) C₁
    let gamma (g : ℕ) := (c ^ 2 / (144 * C₁ ^ 2)) * (denseEpsilon g (ns g) ^ 2 / L g ^ 4)
    ∃ E : (g : ℕ) → Set (G.Moduli g (ns g) (fun _ => 0)),
      (∀ g, MeasurableSet (E g)) ∧ Tendsto (fun g => wpProbability G g (ns g) (E g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, gamma g ∈ Ioc 0 1 ∧
        ∀ X ∉ E g,
          ∃ (r : ℕ) (f : Fin r → H.Primitive g (ns g) X)
            (o : T.Orbit g (ns g) r) (ho : T.orbitMem o X f)
            (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components)),
            let R := Cuts.cut o X f ho
            (∀ ζ, ζ ∈ pruningWaists X (δ g) ↔ ζ ∈ range f) ∧
            (graph (T.cut o)).IsTree ∧
            (R.piece root).model.genus = g ∧
            (∀ v (p : (graph (T.cut o)).Walk root v), p.IsPath → (p.length : ℝ) ≤ C₀ * L g) ∧
            (∀ e, (T.cut o).IsSide e (side e) ∧ (T.cut o).SideGenus (side e) 0 ∧
              root ∉ side e) ∧
            (∀ e, (∑ j ∈ side e, (R.piece j).model.surface.area univ) ≤
              ENNReal.ofReal (2 * Real.pi * K g)) ∧
            ∀ (l : SL2Lift (sourceDeck (A.model g (ns g) X).surface)),
              let B := A.model g (ns g) X
              let hcomplete := AC.complete_domain g (ns g) X
              letI : DiscreteTopology l.group := source_lift_discrete B.surface l
              letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
              letI : IsFiniteMeasure (ActualPDE.surfaceArea l.group) :=
                ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area B.surface hcomplete l)⟩
              let F₀ := physicalCut A X f
              let F := cutClasses B.surface hcomplete B.curves l F₀
              let Q := IntrinsicULift.sourceFiniteCutPiece B hcomplete l F₀
                (physicalCut_simple A T AC o X f ho) (physicalCut_disjoint A T AC o X f ho)
              ∃ (p : Fin (T.cut o).components → ℍ) (hp : ∀ j, p j ∈ cutOpen l.group F),
                (∀ j, sourceImage B hcomplete l F (p j) = pruningPieceInterior R j) ∧
                (∀ j, originalNeumannVarianceGap (pieceGroup l.group F (p j))
                  (pieceDomain l.group F (p j))
                  (pieceDomain_interior_nonempty l.group F (p j) (hp j)) (gamma g)) ∧
                ∀ (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group)),
                  ∃ e : ∀ j, SameImageCompletionData (Q (p j) (hp j)) (R.piece j),
                    ∀ Λ, 0 ≤ Λ → ∀ u : rawWindow l.group hG Λ,
                      OriginalCutTreeBasicBounds A T AC Cuts o X f ho l p hp e (b g) (gamma g) hG
                        u.val (rawWindow_smooth l.group hG Λ u) := by
  let L (g : ℕ) := Real.log ((ns g : ℝ) + 2)
  let b (g : ℕ) := (Real.sqrt (L g))⁻¹
  obtain ⟨E, hE, hlim, hgood⟩ := pruning_neumann_gaps_from_finiteCut_m1
    A T AC Cuts C MI RG hm1 id ns tendsto_id hn C₀ C₁ c hC₀ hC₁ hc hcδ
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ 2
      (tendsto_natCast_atTop_atTop.comp (WP.V5.DenseShifts.dense_cusps_tendsto ns hn)))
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
  intro hG
  have hL₀ : 0 < L g := zero_lt_one.trans hLg
  have hS₀ : 0 < Real.sqrt (L g) := Real.sqrt_pos.mpr hL₀
  have hδb : qPruningLength (ns g) < b g := by
    change (L g)⁻¹ < (Real.sqrt (L g))⁻¹
    exact inv_strictAnti₀ hS₀ (Real.sqrt_lt_self_iff.mpr hLg)
  have hshort (i : Fin r) : H.length (f i) < b g :=
    (mem_pruningWaists.mp ((hfamily (f i)).mpr (mem_range_self i))).1.trans_lt hδb
  exact original_q9_on_raw_low_window A T AC Cuts o X f ho l p hp hY (b g)
    (inv_pos.mpr hS₀) hshort hsmall.le hG _ hgoodg.1.1 hgoodg.1.2 hgap

end WP.V5.Stage1.PruningCutTreeBasic
