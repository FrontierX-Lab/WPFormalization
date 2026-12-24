import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningActualFiniteCutM1
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningWeakEvent

/-! The original Q.5 and Q.9 conclusions with the actual source comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.EndpointCuts

open Set Filter MeasureTheory WP.External WP.V5.DenseGeometry WP.V5.EndpointWaists
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut WP.V5.Stage1.FermiCollar
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Spectral.RelativeGeodesic WP.RandomGeometry.PlanarCut
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

universe u v w z

/-- The original geometric-to-Neumann comparison on each full source piece. -/
theorem source_piece_neumann_gap_of_actual_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T)
    {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
    (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
    (l : SL2Lift (sourceDeck (A.model g n X).surface)) :
    let B := A.model g n X
    let hcomplete := AC.complete_domain g n X
    letI : DiscreteTopology l.group := source_lift_discrete B.surface l
    letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
    let F₀ := physicalCut A X f
    let F := cutClasses B.surface hcomplete B.curves l F₀
    ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F) (δ u : ℝ),
      0 < δ → δ ≤ 2 * Real.arsinh 1 → u ∈ Ioc (0 : ℝ) 1 →
      let Q := WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece B hcomplete l F₀
        (physicalCut_simple A T AC o X f ho) (physicalCut_disjoint A T AC o X f ho) x hx
      (∀ k, Q.model.curves.length (Q.boundary.curve k) ≤ δ) →
      ENNReal.ofReal u ≤ internalCommonBoundaryInfimum Q →
      originalNeumannVarianceGap (pieceGroup l.group F x)
        (pieceDomain l.group F x) (pieceDomain_interior_nonempty l.group F x hx) (u ^ 2 / 144) :=
  source_piece_neumann_gap_of_finiteCut_m1 A T AC (sourceFiniteCutM1_actual A T AC) o f ho l

/-- The original Q.5 high-probability event on the actual pruning pieces. -/
theorem pruning_neumann_gaps_from_actual_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / gs i) atTop atTop)
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) :
    let K := fun i => qWaistCutoff (gs i) (ns i) C₁
    let δ := fun i => qPruningLength (ns i)
    let gamma := fun i => (c ^ 2 / (144 * C₁ ^ 2)) *
      (denseEpsilon (gs i) (ns i) ^ 2 / Real.log ((ns i : ℝ) + 2) ^ 4)
    ∃ E : (i : ℕ) → Set (G.Moduli (gs i) (ns i) (fun _ => 0)),
      (∀ i, MeasurableSet (E i)) ∧
      Tendsto (fun i => wpProbability G (gs i) (ns i) (E i)) atTop (nhds 0) ∧
      ∀ᶠ i in atTop, gamma i ∈ Ioc 0 1 ∧
        ∀ X ∉ E i,
          ∃ (r : ℕ) (f : Fin r → H.Primitive (gs i) (ns i) X)
            (o : T.Orbit (gs i) (ns i) r) (ho : T.orbitMem o X f)
            (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components)),
            let R := Cuts.cut o X f ho
            (∀ γ, γ ∈ pruningWaists X (δ i) ↔ γ ∈ range f) ∧
            (graph (T.cut o)).IsTree ∧
            (R.piece root).model.genus = gs i ∧
            (∀ v (p : (graph (T.cut o)).Walk root v), p.IsPath →
              (p.length : ℝ) ≤ C₀ * Real.log ((ns i : ℝ) + 2)) ∧
            (∀ e, (T.cut o).IsSide e (side e) ∧ (T.cut o).SideGenus (side e) 0 ∧
              root ∉ side e) ∧
            (∀ e, (∑ j ∈ side e, (R.piece j).model.surface.area univ) ≤
              ENNReal.ofReal (2 * Real.pi * K i)) ∧
            ∀ (l : SL2Lift (sourceDeck (A.model (gs i) (ns i) X).surface)),
              let B := A.model (gs i) (ns i) X
              let hcomplete := AC.complete_domain (gs i) (ns i) X
              letI : DiscreteTopology l.group := source_lift_discrete B.surface l
              letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
              let F₀ := physicalCut A X f
              let F := cutClasses B.surface hcomplete B.curves l F₀
              ∃ (base : Fin (T.cut o).components → ℍ)
                (hbase : ∀ j, base j ∈ cutOpen l.group F),
                (∀ j, sourceImage B hcomplete l F (base j) = pruningPieceInterior R j) ∧
                ∀ j, originalNeumannVarianceGap (pieceGroup l.group F (base j))
                  (pieceDomain l.group F (base j))
                  (pieceDomain_interior_nonempty l.group F (base j) (hbase j)) (gamma i) :=
  pruning_neumann_gaps_from_finiteCut_m1 A T AC Cuts C MI RG
    (sourceFiniteCutM1_actual A T AC) gs ns hg hd C₀ C₁ c hC₀ hC₁ hc hcδ

end WP.V5.EndpointCuts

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
/-- The original Q.9 inequalities from the actual Q.5 piece gaps. -/
theorem pruning_q9_weak_continuum_from_actual_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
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
                      (b g) (gamma g) u hu :=
  pruning_q9_weak_continuum_from_m1 A T AC Cuts C MI RG
    (sourceFiniteCutM1_actual A T AC) gs ns hg hn C₀ C₁ c hC₀ hC₁ hc hcδ

end WP.V5.Stage1.PruningCutTreeBasic
