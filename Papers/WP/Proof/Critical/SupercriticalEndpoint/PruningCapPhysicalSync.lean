import Papers.WP.Proof.Critical.TrueCutRecording.Window
import Papers.WP.Proof.Geometry.CoherentSL.Chosen
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PrunedCutExclusion
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.NativePhysicalFrontier
import Papers.WP.Proof.Geometry.OriginalMarkedCut.SourceBudgets
import Papers.WP.Proof.Geometry.OriginalMarkedCut.Orientation
import Papers.WP.Proof.Spectral.Supercritical.LogCuspBudget.BranchEuler

/-! The Q.5 small cap on a fixed physical waist is determined by its area.
    This identifies its score without identifying the two entire cut catalogues. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison
open WP WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.CompetingCuts WP.V5.CommonBoundary WP.V5.EndpointCuts
open WP.V5.Stage1.LogCuspBudget

private theorem component_cast_mk {Y : Type u} [TopologicalSpace Y] {s t : Set Y}
    (h : s = t) (x : Y) (hx : x ∈ s) :
    Equiv.cast (congrArg (fun q : Set Y => ConnectedComponents ↥q) h)
      (ConnectedComponents.mk (⟨x,hx⟩ : ↥s)) =
      ConnectedComponents.mk (⟨x,h ▸ hx⟩ : ↥t) := by
  subst t
  rfl

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "ell" => chosenSourceLift (BorderedGeometry.surface B)
local instance : DiscreteTopology (ell).group := chosenSourceLift_discrete (B).surface
local instance : IsCancelSMul (ell).group ℍ := chosenSourceLift_free (B).surface

/-- The original physical waist corresponding to an old primitive. -/
def ambientSingletonWaistWindow (γ : H.Primitive g n X) (hγ : H.simple γ)
    (δ : ℝ) (hδ : H.length γ ≤ δ) : Window B 1 δ :=
  ⟨fun _ => A.primitiveEquiv g n X γ,fun _ _ _ => Subsingleton.elim _ _,
    fun _ => (AC.simple_iff g n X γ).mp hγ,fun i j h => (h (Subsingleton.elim i j)).elim,
    fun _ => by simpa only [A.length_eq] using hδ⟩

include Cuts in
/-- On one original waist, two planar labels with area less than half
    the original surface give the same cusp number and hence the same
    cap score. The area criterion picks the actual small complementary
    chamber and does not depend on its labels. -/
theorem same_small_original_waist_cusp_count (hg : 1 ≤ g)
    (γ : H.Primitive g n X) (hγ : H.simple γ) (δ : ℝ) (hδ : H.length γ ≤ δ)
    (β : Fin n ≃ ParabolicCuspClass (ell).group)
    (S₀ S₁ : Finset (Fin n)) (hOld : H.planarSide γ = some S₀)
    (hNew : (descriptor B hc ell β (ambientSingletonWaistWindow A T AC X γ hγ δ hδ)).PlanarSide 0 S₁)
    (hSmall₀ : 2 * S₀.card < 2*g+n) (hSmall₁ : 2 * S₁.card < 2*g+n) :
    S₀.card = S₁.card := by
  let σ := ambientSingletonWaistWindow A T AC X γ hγ δ hδ
  let f : Fin 1 → H.Primitive g n X := fun _ => γ
  let κ := nativeTuple B hc ell σ
  let hI := nativeTuple_injective B hc ell σ
  let hS := nativeTuple_simple B hc ell σ
  let hD := nativeTuple_disjoint B hc ell σ
  let D := WP.V5.Stage1.OriginalMarkedCut.cutData B hc ell κ hI hS hD β
  let Q := WP.V5.Stage1.OriginalMarkedCut.pieceAt B hc ell κ hI hS hD β
  let J := WP.V5.Stage1.OriginalMarkedCut.sourceComponentIndex B hc ell κ hI hS hD β
  have hTrace (i : Fin 1) :
      WP.V5.Stage1.OriginalMarkedCut.sourceCurve B hc ell κ i = A.primitiveEquiv g n X (f i) := by
    change (primitiveEquiv (B).surface hc (B).curves ell).symm
      ((primitiveEquiv (B).surface hc (B).curves ell) (A.primitiveEquiv g n X γ)) = _
    exact Equiv.symm_apply_apply _ _
  have hComplement : cutComplement A f = WP.V5.Stage1.OriginalMarkedCut.sourceComplement B hc ell κ := by
    ext x
    simp only [cutComplement,WP.V5.Stage1.OriginalMarkedCut.sourceComplement,mem_ofPred_eq,hTrace]
  let eC : ConnectedComponents (cutComplement A f) ≃
      ConnectedComponents (WP.V5.Stage1.OriginalMarkedCut.sourceComplement B hc ell κ) :=
    Equiv.cast (congrArg (fun s : Set (B).surface.Point => ConnectedComponents ↥s) hComplement)
  let E : ConnectedComponents (cutComplement A f) ≃ Fin D.components := eC.trans J
  have hMk (x : (B).surface.Point) (hx : x ∈ cutComplement A f) :
      E (ConnectedComponents.mk ⟨x,hx⟩) =
        J (ConnectedComponents.mk ⟨x,hComplement ▸ hx⟩) :=
    congrArg J (component_cast_mk hComplement x hx)
  change D.PlanarSide 0 S₁ at hNew
  obtain ⟨U,hU,hGen,hLabels⟩ := hNew
  have hConn : D.ConnectedWithin Finset.univ :=
    WP.V5.Stage1.OriginalMarkedCut.cut_connected B hc ell κ hI hS hD β
  have hCard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  have hUpos := Finset.card_pos.mpr hU.1
  have hPos := Finset.card_pos.mpr hU.2.1
  have hMax := OneEdgeCut.components_le_two D hConn
  rw [Finset.card_univ,Fintype.card_fin] at hCard
  have hTwo : D.components = 2 := by omega
  have hOne : U.card = 1 := by omega
  have hNativeTwo : TwoSide D := ⟨hTwo,fun i => by
    rw [Subsingleton.elim i 0]
    exact OneEdgeCut.endpoints_ne D hConn hTwo⟩
  have hOriginal := (original_source_two_side_iff_actual_frontier B hc ell κ hI hS hD β).mp hNativeTwo
  have hRegion (a : Fin D.components) :
      (Q a).point '' intrinsicInterior (Q a).model = physicalComponentRegion A f (E.symm a) := by
    rw [WP.V5.Stage1.OriginalMarkedCut.pieceAt_image]
    ext x
    constructor
    · rintro ⟨hx,hJ⟩
      let hx' : x ∈ cutComplement A f := hComplement.symm ▸ hx
      refine ⟨hx',E.injective ?_⟩
      rw [E.apply_symm_apply,hMk]
      exact hJ
    · rintro ⟨hx,hE⟩
      let hx' : x ∈ WP.V5.Stage1.OriginalMarkedCut.sourceComplement B hc ell κ := hComplement ▸ hx
      refine ⟨hx',?_⟩
      calc
        _ = E (ConnectedComponents.mk ⟨x,hx⟩) := (hMk x hx).symm
        _ = E (E.symm a) := congrArg E hE
        _ = a := E.apply_symm_apply a
  have hChamber (K : ConnectedComponents (cutComplement A f)) :
      originalSourceChamber B hc ell κ (J.symm (E K)) = physicalComponentRegion A f K := by
    calc
      _ = (Q (E K)).point '' intrinsicInterior (Q (E K)).model := by
        rw [WP.V5.Stage1.OriginalMarkedCut.pieceAt_image]
        ext x
        simp only [originalSourceChamber,mem_ofPred_eq]
        apply exists_congr
        intro hp
        exact J.eq_symm_apply
      _ = physicalComponentRegion A f (E.symm (E K)) := hRegion (E K)
      _ = _ := by rw [E.symm_apply_apply]
  have hCommon : PhysicalCommonBoundary A f := by
    refine ⟨(Nat.card_congr eC).trans hOriginal.1,?_⟩
    intro i K
    rw [←hTrace i,←hChamber K]
    exact hOriginal.2 i (J.symm (E K))
  obtain ⟨K₀,hK₀⟩ := planar_component_area A T AC Cuts hg f hγ hCommon S₀ hOld
  have hArea (a : Fin D.components) :
      (B).surface.area (physicalComponentRegion A f (E.symm a)) = (Q a).model.surface.area univ := by
    rw [←hRegion]
    exact (WP.V5.Stage1.OriginalMarkedCut.pieceAt_region B hc ell κ hI hS hD β a).area_image
  obtain ⟨a₁,ha₁⟩ := Finset.card_eq_one.mp hOne
  have hCost := planar_side_euler_cost D 0 U hU hGen
  rw [hLabels,ha₁] at hCost
  simp only [Finset.sum_singleton,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hCost
  have hK₁ : ((Q a₁).model.surface.area univ).toReal = 2*Real.pi*((S₁.card:ℝ)-1) := by
    rw [WP.V5.Stage1.OriginalMarkedCut.sourceArea_eq B hc ell κ hI hS hD β a₁,hCost]
  let a₀ := E K₀
  have hEq₀ : E.symm a₀ = K₀ := E.symm_apply_apply K₀
  have hA₀ : ((Q a₀).model.surface.area univ).toReal = 2*Real.pi*((S₀.card:ℝ)-1) := by
    rw [← hArea a₀,hEq₀]
    exact hK₀
  have hEq : a₀ = a₁ := by
    by_contra hne
    have hPair : ({a₀,a₁} : Finset (Fin D.components)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hne,hTwo])
    have hSum := WP.V5.Stage1.OriginalMarkedCut.area_partition B hc ell κ hI hS hD β
    change (B).surface.area univ = ∑ a, (Q a).model.surface.area univ at hSum
    rw [←hPair,Finset.sum_pair hne] at hSum
    have hReal := congrArg ENNReal.toReal hSum
    rw [ENNReal.toReal_add (Q a₀).model.surface.finite_area (Q a₁).model.surface.finite_area,
      hA₀,hK₁,(B).gauss_bonnet,ENNReal.toReal_ofReal (by positivity)] at hReal
    have hEuler := (B).euler_eq
    rw [(A.topology g n X).1,(A.topology g n X).2,A.cusped g n X,add_zero] at hEuler
    have hNat : (S₀.card+S₁.card)+2 < (B).negativeEuler+4 := by omega
    have hRe : (S₀.card:ℝ)+(S₁.card:ℝ)+2 < ((B).negativeEuler:ℝ)+4 := by exact_mod_cast hNat
    have hF : 2*Real.pi*((B).negativeEuler:ℝ) =
        2*Real.pi*((S₀.card:ℝ)+(S₁.card:ℝ)-2) := hReal.trans (by ring)
    have hp := mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity) hF
    linarith
  rw [hEq,hK₁] at hA₀
  have hCardEq := mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity) hA₀
  exact_mod_cast (show (S₀.card:ℝ) = (S₁.card:ℝ) by linarith)

end WP.V5.Stage1.PruningCapScoreComparison
