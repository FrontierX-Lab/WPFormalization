import Papers.WP.Proof.Geometry.ActualCutNeighborhood.SameImage
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.SingleWaistIsolation
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalLeafMovingCount
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalGoodPants

/-! The embedding and separation in the paper's geometric good-pants
condition give the simultaneous (K.17) supports on that same WP surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Metric WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.CutNeighborhood
open WP.V5.Stage1.PrimitiveTransport
open WP.V5.PreassignedCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B₀ : SourceBundle A hc₀} {W₀ : ClassicalWPSource B₀}

/-- The simultaneous trial tube is the literal open metric neighborhood of
the original closed pants, on the same source surface. -/
theorem source_original_pants_neighborhood_eq_metric_radius
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (g n k : ℕ) (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
    (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (l : SL2Lift (sourceDeck (A.model g n X).surface)) (v : Fin (T.cut o).components) (z : ℍ) :
    let B := A.model g n X
    let hc := AC.complete_domain g n X
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
    let P := (Cuts.cut o X κ hκ).piece v
    z ∈ cutOpen l.group F →
    sourceImage B hc l F z = P.point '' intrinsicInterior P.model →
    ∀ R : ℝ,
      sourceIsometry B.surface hc l '' (ambientMap l.group F z '' coreNeighborhood l.group F z R) =
        {x | infDist x (range P.point) < R} := by
  dsimp only
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  let _ := source_lift_discrete B.surface l
  let _ := source_lift_free B.surface l
  let K := physicalCut A X κ
  let F := cutClasses B.surface hc B.curves l K
  let e := sourceIsometry B.surface hc l
  let P := (Cuts.cut o X κ hκ).piece v
  let π := OrbitSurface.projection l.group
  let C := pieceDomain l.group F z
  intro hz hImage R
  have hSimple := mappedFiniteCut_simple B.surface hc B.curves l K (physicalCut_simple A T AC o X κ hκ)
  have hDisjoint := mappedFiniteCut_disjoint B.surface hc B.curves l K (physicalCut_disjoint A T AC o X κ hκ)
  have hCore : e '' (π '' C) = range P.point := by
    have hC : closure (ambientComponentImage l.group F z) = π '' C :=
      RegionCompletion.closure_ambientComponentImage l.group F z hz hSimple hDisjoint
    calc
      _ = closure (sourceImage B hc l F z) := by
        rw [← hC]
        exact e.toHomeomorph.image_closure _
      _ = _ := by
        rw [hImage]
        exact (intrinsic_point_range_eq_closure_interior _ (Cuts.region o X κ hκ v)).symm
  rw [ambient_coreNeighborhood_eq_metric_radius l.group F z hz R]
  change e '' {p | infDist p (π '' C) < R} = {x | infDist x (range P.point) < R}
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  have hDist : infDist (e y) (range P.point) = infDist y (π '' C) := by
    rw [← hCore, infDist_image e.isometry]
  change e y ∈ e '' {p | infDist p (π '' C) < R} ↔ infDist (e y) (range P.point) < R
  rw [hDist]
  constructor
  · rintro ⟨w,hw,he⟩
    exact e.injective he ▸ hw
  · intro hy
    exact ⟨y,hy,rfl⟩

/-- Literal embedding and separation give joint injectivity for every
choice of chambers over the same original marked pants. -/
theorem joint_original_neighborhood_of_physical_isolation
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
    (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (leaf : Fin k → Fin (T.cut o).components) (hLeaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (R : ℝ) :
    let B := A.model g n X
    let hc := AC.complete_domain g n X
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
    let E (i : Fin k) : Finset (Classes.Primitive l.group) :=
      {primitiveEquiv B.surface hc B.curves l (A.primitiveEquiv g n X (κ i))}
    let P (i : Fin k) := (Cuts.cut o X κ hκ).piece (leaf i)
    let Y (i : Fin k) := (P i).point '' intrinsicInterior (P i).model
    (∀ i, z i ∈ cutOpen l.group F) →
    (∀ i, sourceImage B hc l F (z i) = Y i) →
    (∀ i, ∃ w ∈ cutOpen l.group (E i), sourceImage B hc l (E i) w = Y i ∧
      InjOn (ambientMap l.group (E i) w) (coreNeighborhood l.group (E i) w R)) →
    (∀ i j, i ≠ j → ∀ p ∈ range (P i).point, ∀ q ∈ range (P j).point, 2*R < dist p q) →
    Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => R)) := by
  dsimp only
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  let _ := source_lift_discrete B.surface l
  let _ := source_lift_free B.surface l
  let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
  let E (i : Fin k) : Finset (Classes.Primitive l.group) :=
    {primitiveEquiv B.surface hc B.curves l (A.primitiveEquiv g n X (κ i))}
  intro hz hImage hIndividual hSeparate
  have hSingle (i : Fin k) : InjOn (ambientMap l.group (E i) (z i)) (coreNeighborhood l.group (E i) (z i) R) := by
    obtain ⟨w,hw,hW,hInj⟩ := hIndividual i
    obtain ⟨hC,_,_⟩ := native_pants_leaf_single_waist_cut A T AC Cuts o X κ hκ l
      leaf hLeaf i (z i) (hz i) (hImage i)
    have hz' : z i ∈ cutOpen l.group (E i) :=
      cutComponent_subset l.group (E i) (z i) (hC ▸ mem_cutComponent l.group F (z i) (hz i))
    have hSource : sourceImage B hc l (E i) (z i) = sourceImage B hc l F (z i) := by
      rw [sourceImage_eq,sourceImage_eq]
      exact congrArg (fun V => B.surface.project '' V) hC.symm
    have hEq : ambientComponentImage l.group (E i) w = ambientComponentImage l.group (E i) (z i) :=
      (Set.image_injective.mpr (sourceIsometry B.surface hc l).injective) (hW.trans ((hSource.trans (hImage i)).symm))
    exact coreNeighborhood_injective_of_sameImage l.group (E i) (E i) w (z i) hw hz' hEq R hInj
  exact joint_original_pants_neighborhood_of_single_waist_and_separation A T AC Cuts o X κ hκ l
    leaf hLeaf z R hz hImage hSingle (fun i j hij p hp q hq => (hSeparate i j hij p hp q hq).le)

/-- Physical cutoffs for the individually embedded and mutually separated
original pants, preserving the full pants and their complete pair of cusps.
The individual cut can use any actual chamber lift over the same pants. -/
theorem source_original_K17_disjoint_trials_of_physical_isolation
    (D : ClassicalBorderedSlices W₀)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (g n k : ℕ) (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
    (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (hB : DeckRegularity (A.model g n X).surface)
    (l : SL2Lift (sourceDeck (A.model g n X).surface)) :
    let B := A.model g n X
    let hc := AC.complete_domain g n X
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
    let E (i : Fin k) : Finset (Classes.Primitive l.group) :=
      {primitiveEquiv B.surface hc B.curves l (A.primitiveEquiv g n X (κ i))}
    ∀ (leaf : Fin k → Fin (T.cut o).components) (_hLeaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
      (c a : ℝ) (_hc : 0 < c) (_ha : 0 < a) (_hDef : ∀ i,a*c^2 ≤ 1/4-modelEnergy (H.length (κ i))),
    let R := edgeGoodRadius g c
    let P (i : Fin k) := (Cuts.cut o X κ hκ).piece (leaf i)
    let Y (i : Fin k) := (P i).point '' intrinsicInterior (P i).model
    (∀ i, ∃ w ∈ cutOpen l.group (E i), sourceImage B hc l (E i) w = Y i ∧
      InjOn (ambientMap l.group (E i) w) (coreNeighborhood l.group (E i) w R)) →
    (∀ i j, i ≠ j → ∀ p ∈ range (P i).point, ∀ q ∈ range (P j).point, 2*R < dist p q) →
    ∃ (z : Fin k → ℍ) (_hz : ∀ i,z i ∈ cutOpen l.group F),
      (∀ i, sourceImage B hc l F (z i) = Y i) ∧
      Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => R)) ∧
      let V (i : Fin k) := ambientMap l.group F (z i) '' coreNeighborhood l.group F (z i) R
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      ∀ i, ActualNativeMovingFunnelTrial l.group (V i) g c a
        (modelEnergy (H.length (κ i))) (H.length (κ i)) := by
  dsimp only
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  let _ := source_lift_discrete B.surface l
  let _ := source_lift_free B.surface l
  let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
  intro leaf hLeaf c a hc' ha hDef
  let R := edgeGoodRadius g c
  intro hIndividual hSeparate
  obtain ⟨z,hz,hImage,hTrials⟩ := source_original_pants_leaf_joint_trials D M N FF hs03
    T AC Cuts g n k o X κ hκ hB l g leaf hLeaf c a hc' ha hDef
  have hInj := joint_original_neighborhood_of_physical_isolation T AC Cuts o X κ hκ l
    leaf hLeaf z R hz hImage hIndividual hSeparate
  exact ⟨z,hz,hImage,hInj,((joint_projection_injective_iff l.group (fun _ => F) z (fun _ => R)).mp hInj).2,hTrials hInj⟩


/-- The physical (K.17) trials use the original good-pants catalogue and its
common reported radius. The exact disjoint support conditions are derived
from catalogue membership on the same surface and cut. -/
theorem source_original_K17_disjoint_trials_of_good_catalogue
    (D : ClassicalBorderedSlices W₀)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {g n k : ℕ} (hg : 1 ≤ g) (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
    (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (hB : DeckRegularity (A.model g n X).surface)
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (leaf : Fin k → Fin (T.cut o).components) (hLeaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (S c a : ℝ) (hc' : 0 < c) (ha : 0 < a)
    (hDef : ∀ i, a*c^2 ≤ 1/4-modelEnergy (H.length (κ i)))
    (hMem : ∀ i, κ i ∈ H.shortPlanar X 2 S)
    (hGood : ∀ i, originalMovingPantsGood AC Cuts hg X S l (edgeGoodRadius g c) ⟨κ i,hMem i⟩) :
    let B := A.model g n X
    let hc := AC.complete_domain g n X
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
    let R := edgeGoodRadius g c
    let P (i : Fin k) := (Cuts.cut o X κ hκ).piece (leaf i)
    ∃ (z : Fin k → ℍ) (_hz : ∀ i,z i ∈ cutOpen l.group F),
      (∀ i, sourceImage B hc l F (z i) = (P i).point '' intrinsicInterior (P i).model) ∧
      Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => R)) ∧
      let V (i : Fin k) := ambientMap l.group F (z i) '' coreNeighborhood l.group F (z i) R
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      ∀ i, ActualNativeMovingFunnelTrial l.group (V i) g c a
        (modelEnergy (H.length (κ i))) (H.length (κ i)) := by
  obtain ⟨hEmbed,hSep⟩ := originalMovingGood_isolation_of_actual_cut AC Cuts hg X S l
    (edgeGoodRadius g c) o κ hκ leaf hLeaf hMem hGood
  exact source_original_K17_disjoint_trials_of_physical_isolation D M N FF hs03 T AC Cuts
    g n k o X κ hκ hB l leaf hLeaf c a hc' ha hDef hEmbed hSep

end WP.V5.Stage1.LiteralCutTransplant
