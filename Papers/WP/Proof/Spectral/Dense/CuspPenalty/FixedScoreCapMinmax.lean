import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SubcubicFixedScoreCaps
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.FixedScoreTrialStar
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedStarLower
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentLeafTrace
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCanonicalPieces

/-! Coarse physical collar trials of Corollary 18.4, without the
persistence-window estimates or the Cheeger comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.DenseGeometry
open WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.NativeRetainedStar WP.V5.Stage1.ActualLowSpaceJ
open WP.V5.Stage1.PruningAttachment WP.V5.Stage1.PruningRetainedStarLower WP.V5.Stage1.LeafNeighborhood
open WP.V5.Task2.CriticalMoving WP.RandomGeometry.PlanarCut
open WP.V5.Spectral.SupercriticalStar WP.V5.EndpointWaists WP.V5.DenseCapCount
universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
  (γ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X γ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance fixedCapTrialDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance fixedCapTrialFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X γ)

include AC Cuts ho in
/-- The actual collar trial gives at least r−1 positive eigenvalues from
r distinct admissible compact-mark caps. The denominator is the true cut
mass, not a cap-area proxy supplied as a premise. -/
theorem actual_fixed_score_cap_minmax (hg : 1 ≤ g) (hn : 2 ≤ n)
    (root : Fin (T.cut o).components) (hroot : 0 < (T.cut o).genus root)
    (U : Fin r → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (U i)) (hgen : ∀ i, (T.cut o).SideGenus (U i) 0)
    (hlabel : ∀ i, H.planarSide (γ i) = some ((T.cut o).cuspSet (U i)))
    (hLeaf : ∀ i, U i = {childEnd (T.cut o) U i})
    (R b δ t : ℝ) (hb : 0 < b) (hsmall : b ≤ (2*Real.exp 1)⁻¹)
    (hbπ : b ≤ Real.pi/6) (hδ : δ ≤ b/4) (ht : 0 < t) (ht4 : t < 1/4)
    (hlen : ∀ i, H.length (γ i) ≤ δ)
    (hscore : ∀ i, capScore P g n ((T.cut o).cuspSet (U i)).card (H.length (γ i)) ≤ R)
    (hRate : R/denseS P g n ≤ t*Real.pi^2/2)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface l.group))) :
    ((r-1 : ℕ):ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ t} := by
  choose p hp hY _he using fun j => exists_original_component_native_completion A T AC Cuts o X γ ho l j
  have hlt (i : Fin r) : H.length (γ i) < b := (hlen i).trans_lt (by linarith)
  let K := actualTrimmedAmbient l.group F b
  let E := retainedSourceEdges A T AC o X γ l p U K b t
  let m₀ := nativeRetainedRootMass A T AC o X γ l p U b t
  let m := nativeRetainedLeafMass A T AC o X γ l p U b t
  let k := nativeRetainedConductance A T AC o X γ l p U b t
  have hm₀ : 0 < m₀ := actual_retained_root_mass_pos A T AC Cuts o X γ ho l p hp hY U
    hside hgen root hroot b t hb.le hlt hsmall (fun i _ => hLeaf i)
  have hcoeff (i : Fin r) :
      0 < nativeSideMass A T AC o X γ l p (U i) K ∧
        conductance (H.length (γ i)) (physicalTrimmingRadius (H.length (γ i)) b) ≤
          t * nativeSideMass A T AC o X γ l p (U i) K := by
    let q := (((T.cut o).cuspSet (U i)).card:ℝ)-1
    have hcard := H.planar_stable (γ i) _ (hlabel i)
    have hq : 0 < q := by
      have hCardReal : (2:ℝ) ≤ ((T.cut o).cuspSet (U i)).card := by exact_mod_cast hcard
      dsimp only [q]
      linarith only [hCardReal]
    have hMass := native_trimmed_planar_cap_mass_lower T A AC Cuts o X γ ho l p hp hY
      i (U i) (hside i) (hgen i) b δ hb.le hδ hsmall hlen
    have hHalf : (1/2:ℝ) ≤ 1-3*b/Real.pi := by
      have h := (div_le_iff₀ Real.pi_pos).mpr (show 3*b ≤ (1/2:ℝ)*Real.pi by linarith)
      linarith
    have hm : Real.pi*q ≤ nativeSideMass A T AC o X γ l p (U i) K := by
      have h₁ := mul_le_mul_of_nonneg_right hHalf (by positivity : 0 ≤ 2*Real.pi*q)
      change (1-3*b/Real.pi)*(2*Real.pi*q) ≤ nativeSideMass A T AC o X γ l p (U i) K at hMass
      convert h₁.trans hMass using 1
      ring
    refine ⟨(mul_pos Real.pi_pos hq).trans_le hm,?_⟩
    have hC := (actual_trimming_conductance_error _ δ b (H.length_pos _) (hlen i) hδ).2
    have hδ' : 1 + 4*δ/b ≤ 2 := by
      have he := (div_le_iff₀ hb).mpr (show 4*δ ≤ (1:ℝ)*b by linarith)
      linarith
    have hℓ := (capScore_le_iff_length_le P hg hn hcard R _).mp (hscore i)
    have hℓ' : H.length (γ i) ≤ (t*Real.pi^2/2)*q := by
      calc
        _ ≤ (R/denseS P g n)*q := by
          convert hℓ using 1
          unfold capScoreRadius q
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hRate hq.le
    calc
      _ ≤ (H.length (γ i)/Real.pi)*(1+4*δ/b) := hC
      _ ≤ (H.length (γ i)/Real.pi)*2 := mul_le_mul_of_nonneg_left hδ' (div_nonneg (H.length_pos _).le Real.pi_pos.le)
      _ ≤ ((t*Real.pi^2/2)*q/Real.pi)*2 := by gcongr
      _ = t*(Real.pi*q) := by field_simp [Real.pi_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hm ht.le
  have hE : E = Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro i _
    exact ⟨(hcoeff i).1,(div_le_iff₀ (hcoeff i).1).mpr (hcoeff i).2⟩
  have hcard : E.card = r := by rw [hE,Finset.card_univ,Fintype.card_fin]
  have hpos := actual_selected_masses_conductances_pos A T AC o X γ l p U b t hlt
  have hκ (j : Fin E.card) : k j ≤ t*m j := (hcoeff (selectedEdge E j)).2
  have hs := complex_fixed_score_star_lower_count m₀ m k hm₀ hpos.1 hpos.2 t ht.le hκ
  have hs' : r-1 ≤ starPositiveCount m₀ m k t :=
    (le_of_eq (congrArg (fun x : ℕ => x-1) hcard.symm)).trans hs
  have hrootU (i) : root ∉ U i :=
    root_not_mem_planar_side (T.cut o) (T.cut_connected o) (fun i => ⟨U i,hside i⟩)
      root hroot i (U i) (hside i) (hgen i)
  have hnest (i : Fin r) (_ : i ∈ E) (j : Fin r) (_ : j ∈ E) : ¬ U i ⊂ U j := by
    intro h
    have hh := Finset.card_lt_card h
    rw [hLeaf i,hLeaf j] at hh
    simp only [Finset.card_singleton,lt_self_iff_false] at hh
  have hcount := retained_star_count_le_original_spectrum A T AC Cuts o X γ ho l p hp hY U b t
    root hb.le hsmall hlt hside hrootU hnest hm₀ hG hnc t ht.le ht4
  exact (by exact_mod_cast hs' : ((r-1 : ℕ):ℝ≥0∞) ≤ (starPositiveCount m₀ m k t:ℝ≥0∞)).trans hcount

end WP.V5.DenseGeometry
