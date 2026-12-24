import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningM1Gap
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutClosingProof
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualTerminalIsotopyInput

/-! Lemma M.1 on the original WP cuts used in Q.5. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set WP.External WP.External.Classical WP.V5.DenseGeometry WP.V5.EndpointWaists
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Spectral.RelativeGeodesic
open scoped UpperHalfPlane MatrixGroups ENNReal

universe u v w z

private abbrev FiniteCutPredicate :=
  ∀ (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ],
    OrbitSurface.area Δ univ ≠ ⊤ →
    ∀ F : Finset (Classes.Primitive Δ),
      (∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
        (Ico 0 (Classes.length Δ c))) →
      (∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d)) →
      ∀ x : ℍ, x ∈ cutOpen Δ F → Prop

private def ForAllSourceFiniteCuts
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (localCondition : FiniteCutPredicate) : Prop :=
  ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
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
    let hf := source_lift_finite_area B.surface hcomplete l
    ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F), localCondition l.group hf F hs hd x hx

private abbrev CutInputsAfterPlacement : FiniteCutPredicate :=
  fun Δ [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] hf F hs hd x hx =>
    NeatProperArcTube (pieceGroup Δ F x) (pieceDomain Δ F x) ∧
      CompactRegularRelativeLevelComponents Δ hf F hs hd x hx ∧
      SignedCutTransport (pieceGroup Δ F x) (pieceDomain Δ F x) ∧
      StraighteningArclength (pieceGroup Δ F x) (pieceDomain Δ F x)

private abbrev TerminalCutInputs : FiniteCutPredicate :=
  fun Δ [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] hf F hs hd x hx =>
    CutTerminalIsotopyInput Δ hf F hs hd x hx ∧ CutInputsAfterPlacement Δ hf F hs hd x hx

/-- M.1 Step 4 on every original source cut, SL lift, and component. -/
def SourceFiniteCutM1Step4
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) : Prop :=
  ForAllSourceFiniteCuts A T AC CutTerminalIsotopyInput

/-- Step 4 holds on every original source cut and every original SL lift. -/
theorem sourceFiniteCutM1Step4_actual
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) : SourceFiniteCutM1Step4 A T AC := by
  intro g n r X o f ho l
  let B := A.model g n X
  let hcomplete := AC.complete_domain g n X
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  let F₀ := physicalCut A X f
  let F := cutClasses B.surface hcomplete B.curves l F₀
  let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
    B.curves l F₀ (physicalCut_simple A T AC o X f ho)
  let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
    B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
  let hf := source_lift_finite_area B.surface hcomplete l
  change ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F), CutTerminalIsotopyInput l.group hf F hs hd x hx
  intro x hx
  exact finiteCut_terminalIsotopyInput_actual l.group hf F hs hd x hx

/-- Remaining local inputs for M.1 on the same pieces as Step 4. -/
def SourceFiniteCutM1InputsAfterPlacement
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) : Prop :=
  ForAllSourceFiniteCuts A T AC CutInputsAfterPlacement

/-- Local geometry on every original source cut, every SL lift and every
component represented by a point of the lifted cut complement. -/
def SourceFiniteCutM1TerminalInputs
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) : Prop :=
  ForAllSourceFiniteCuts A T AC TerminalCutInputs

private abbrev TerminalCutInputsWithNeumann : FiniteCutPredicate :=
  fun Δ [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] hf F hs hd x hx =>
    TerminalCutInputs Δ hf F hs hd x hx ∧
      FiniteCutSmoothRelativeNeumannCheeger Δ F x hx ∧
      FiniteCutReturningArcDisks Δ F hs hd x hx

/-- Local geometry, relative Neumann Cheeger and returning-arc disks on
the same original source cut, SL lift and component. -/
def SourceFiniteCutM1GeometricAnalyticInputs
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) : Prop :=
  ForAllSourceFiniteCuts A T AC TerminalCutInputsWithNeumann

private theorem sourceFiniteCutM1_of_local
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) {localCondition : FiniteCutPredicate}
    (hLocal : ForAllSourceFiniteCuts A T AC localCondition)
    (hApply : ∀ (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
      (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
      (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
        (Ico 0 (Classes.length Δ c)))
      (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
      (x : ℍ) (hx : x ∈ cutOpen Δ F),
      localCondition Δ hf F hs hd x hx → FiniteCutLemmaM1 Δ hf F hs hd x hx) :
    SourceFiniteCutM1 A T AC := by
  intro g n r X o f ho l
  let B := A.model g n X
  let hcomplete := AC.complete_domain g n X
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  let F₀ := physicalCut A X f
  let F := cutClasses B.surface hcomplete B.curves l F₀
  let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
    B.curves l F₀ (physicalCut_simple A T AC o X f ho)
  let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
    B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
  let hf := source_lift_finite_area B.surface hcomplete l
  change ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F), FiniteCutLemmaM1 l.group hf F hs hd x hx
  intro x hx
  exact hApply l.group hf F hs hd x hx (hLocal o f ho l x hx)

/-- Apply the conditional finite-cut proof with scalar Sard and local
geometric inputs on the original pieces used by Q.5. -/
theorem sourceFiniteCutM1_of_terminal_isotopy
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (hSard : ScalarPlanarSard)
    (hLocal : SourceFiniteCutM1TerminalInputs A T AC) : SourceFiniteCutM1 A T AC := by
  refine sourceFiniteCutM1_of_local A T AC (localCondition := TerminalCutInputs) hLocal ?_
  intro Δ _ _ hf F hs hd x hx h
  obtain ⟨hPlace, hTube, hLevels, hTransport, hArclength⟩ := h
  exact finiteCut_m1_of_terminal_isotopy Δ hf F hs hd x hx hSard
    hTube hLevels hPlace hTransport hArclength

/-- Use Step 4 as a separate assumption for the original source finite cuts. -/
theorem sourceFiniteCutM1_of_assumed_step4
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (hSard : ScalarPlanarSard)
    (hStep4 : SourceFiniteCutM1Step4 A T AC)
    (hLocal : SourceFiniteCutM1InputsAfterPlacement A T AC) : SourceFiniteCutM1 A T AC := by
  apply sourceFiniteCutM1_of_terminal_isotopy A T AC hSard
  dsimp only [SourceFiniteCutM1TerminalInputs, ForAllSourceFiniteCuts]
  intro g n r X o f ho l x hx
  exact ⟨hStep4 o f ho l x hx, hLocal o f ho l x hx⟩

/-- The local geometry and transport after placement suffice for M.1 on
all original cuts. The terminal isotopies come from the actual Step 4. -/
theorem sourceFiniteCutM1_of_actual_step4
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (hSard : ScalarPlanarSard)
    (hLocal : SourceFiniteCutM1InputsAfterPlacement A T AC) : SourceFiniteCutM1 A T AC :=
  sourceFiniteCutM1_of_assumed_step4 A T AC hSard (sourceFiniteCutM1Step4_actual A T AC) hLocal

/-- Lemma M.1 with the local Neumann inequality and returning-arc disks
assumed explicitly on the original pieces used by Q.5. -/
theorem sourceFiniteCutM1_of_terminal_isotopy_of_returning_disks_and_neumann_cheeger
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T)
    (hLocal : SourceFiniteCutM1GeometricAnalyticInputs A T AC) : SourceFiniteCutM1 A T AC := by
  refine sourceFiniteCutM1_of_local A T AC
    (localCondition := TerminalCutInputsWithNeumann) hLocal ?_
  intro Δ _ _ hf F hs hd x hx h
  obtain ⟨⟨hPlace, hTube, hLevels, hTransport, hArclength⟩, hNeumann, hDisk⟩ := h
  exact finiteCut_m1_of_terminal_isotopy_of_returning_disks_and_neumann_cheeger
    Δ hf F hs hd x hx hNeumann hTube hLevels hDisk hPlace hTransport hArclength

end WP.V5.EndpointCuts
