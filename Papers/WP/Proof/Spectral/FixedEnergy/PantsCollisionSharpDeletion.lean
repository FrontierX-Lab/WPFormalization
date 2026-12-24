import Papers.WP.Proof.Spectral.FixedEnergy.PantsCollisionSharpSubfamily
import Papers.WP.Proof.Spectral.FixedEnergy.PantsCollisionMultiplicity
import Papers.WP.Proof.Spectral.FixedEnergy.IntersectingWaistMean

/-! The literal fixed-window deletion and its original WP budget in Appendix V. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Asymptotics Classical _root_.Topology
namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.RandomGeometry WP.Critical WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.LeafNeighborhood
open WP.V5.Stage1.SourceBranchArea WP.V5.EndpointCuts WP.V5.Spectral
open WP.V5.Stage1.CarrierCount WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.OriginalMarkedCut

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n : ℕ}
  (β : ∀ Y : G.Moduli g n (fun _ => 0),
    Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n Y).surface).group)
  (X : G.Moduli g n (fun _ => 0))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "l₀" => chosenSourceLift (BorderedGeometry.surface (A.model g n X))

/-- Encode an actual sharp collision carrier as one of the native roots
counted at the stated window. The root's Euler characteristic bounds its
type independently of the size of the length window. -/
private theorem sharp_collision_carrier_in_typed_pool
    {r : ℕ} (o : T.Orbit g n r) (κ : Fin r → H.Primitive g n X)
    (hκ : T.orbitMem o X κ) (c : Fin (T.cut o).components)
    (hr : 1 ≤ r) (W : ℝ) (hlen : (∑ e, H.length (κ e)) ≤ W)
    (hStar : ∀ e, ∃ b : Fin 2, (T.cut o).edgeVertex (e,b) = c) (hGenus : (T.cut o).genus c = 0)
    (ht :
       (((T.cut o).cuspSet {c}).card = 2 ∧ CutGraphData.degree (T.cut o) c = 2) ∨
       (((T.cut o).cuspSet {c}).card = 3 ∧ CutGraphData.degree (T.cut o) c = 1) ∨
       (((T.cut o).cuspSet {c}).card = 4 ∧ CutGraphData.degree (T.cut o) c = 1)) :
    ∃ a : TypedRootPool A T AC X β 5 W,
      pruningPieceInterior (Cuts.cut o X κ hκ) c =
        (piece B hc l₀ (β X) a.2.2.1 a.2.2.2.val).point ''
          intrinsicInterior (piece B hc l₀ (β X) a.2.2.1 a.2.2.2.val).model := by
  classical
  obtain ⟨σ,c',_,hImage,hEuler,hNativeStar⟩ :=
    actual_star_cut_native_match A T AC Cuts X (β X) κ o hκ hlen c hStar
  let Q := piece B hc l₀ (β X) σ c'
  let D := descriptor B hc l₀ (β X) σ
  let O := Cuts.cut o X κ hκ
  let h := D.genus c'
  let a := CutGraphData.cuspCount D c'
  let k := CutGraphData.degree D c'
  have hCusp : ((T.cut o).cuspSet {c}).card = CutGraphData.cuspCount (T.cut o) c := by
    simp only [MulticurveCutData.cuspSet,Finset.mem_singleton,CutGraphData.cuspCount,Fintype.card_subtype]
  have hOriginalEuler := (O.piece c).model.euler_eq
  rw [O.genus_eq c,hGenus,Nat.add_assoc,←original_boundaryCount_eq_model A T o X κ hκ O c,
    CutGraphData.boundaryCount_eq,←hCusp] at hOriginalEuler
  have hCap : 2 ≤ Q.model.negativeEuler ∧ Q.model.negativeEuler ≤ 3 := by
    change (O.piece c).model.negativeEuler = Q.model.negativeEuler at hEuler
    rw [←hEuler]
    omega
  let N := nativeTuple B hc l₀ σ
  let hi := nativeTuple_injective B hc l₀ σ
  let hs := nativeTuple_simple B hc l₀ σ
  let hd := nativeTuple_disjoint B hc l₀ σ
  have hE := Q.model.euler_eq
  rw [show Q.model.genus = h from pieceAt_genus B hc l₀ N hi hs hd (β X) c',
    show Q.model.cusps = a from pieceAt_cusps B hc l₀ N hi hs hd (β X) c',
    show Q.model.boundaries = k from pieceAt_boundaries B hc l₀ N hi hs hd (β X) c'] at hE
  have hLower : 2 ≤ carrierComplexity h a k := by unfold carrierComplexity; omega
  let ty : IntersectingCarrierType 5 := ⟨(⟨h,by omega⟩,⟨a,by omega⟩,⟨k,by omega⟩),hLower⟩
  let f (i : Fin r) : {s : Fin r × Fin 2 // D.edgeVertex s = c'} :=
    ⟨(i,(hNativeStar i).choose),(hNativeStar i).choose_spec⟩
  have hInj : Function.Injective f := fun i j he => congrArg (fun s => s.val.1) he
  have hrk : r ≤ k := by
    change r ≤ Fintype.card {s : Fin r × Fin 2 // D.edgeVertex s = c'}
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hInj
  refine ⟨⟨ty,⟨r,Finset.mem_Icc.mpr ⟨hr,hrk⟩⟩,σ,⟨c',?_⟩⟩,hImage⟩
  exact (mem_fixedTypeRoots D h a k c').mpr ⟨rfl,rfl,rfl,hNativeStar⟩

/-- The measurable upper bound uses the original window (4S+8R+1)
for every physical curve in the counted marked cut. -/
abbrev sharpPantsCollisionDeletionMajorantAtLift (S R : ℝ)
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : Fin n ≃ ParabolicCuspClass l.group) : ℝ≥0∞ :=
  ((18 * (5 : ℕ).factorial : ℕ) : ℝ≥0∞) * ∑ t : IntersectingCarrierType 5,
    actualFixedTypeMarkedCountAtLift A T AC.complete_domain
      t.val.1.val t.val.2.1.val t.val.2.2.val (4*S+8*R+1) X l labels

def sharpPantsCollisionDeletionMajorant (S R : ℝ) : ℝ≥0∞ :=
  ((18 * (5 : ℕ).factorial : ℕ) : ℝ≥0∞) * ∑ t : IntersectingCarrierType 5,
    actualFixedTypeMarkedCount A T AC.complete_domain β
      t.val.1.val t.val.2.1.val t.val.2.2.val (4*S+8*R+1) X

theorem sharp_pants_collision_deletion_majorant_ne_top (S R : ℝ) :
    sharpPantsCollisionDeletionMajorant A T AC β X S R ≠ ⊤ := by
  unfold sharpPantsCollisionDeletionMajorant
  apply ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
  apply ENNReal.sum_ne_top.mpr
  intro i _
  unfold actualFixedTypeMarkedCount
  apply ENNReal.sum_ne_top.mpr
  intro r _
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity)) ?_
  apply ENNReal.sum_ne_top.mpr
  intro o _
  unfold actualOrderedFixedTypeCount
  rw [tsum_fintype]
  apply ENNReal.sum_ne_top.mpr
  intro σ _
  dsimp only
  split_ifs <;> simp

variable {k : ℕ} (o : T.Orbit g n k) (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local instance exactDeletionDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance exactDeletionFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "Q₀" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

/-- The sharp original collision budget pays for removing all nonisolated
physical model neighborhoods after the crossing-pair reduction. -/
theorem original_pants_isolation_after_sharp_collision_deletion
    (RG : MulticurveRestrictionGeometry G H T) (hg : 4 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (p : Fin k → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (Q₀ (leaf i)).point '' intrinsicInterior (Q₀ (leaf i)).model)
    (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) (hLen : ∀ i, H.length (κ i) ≤ S) :
    ∃ (j : ℕ) (sel : Fin j ↪ Fin k),
      Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin j => F) (p ∘ sel) (fun _ => R)) ∧
      (k : ℝ≥0∞) ≤ (j : ℝ≥0∞) + sharpPantsCollisionDeletionMajorant A T AC β X S R := by
  classical
  let W := 4*S+8*R+1
  let Pool := TypedRootPool A T AC X β 5 W
  let C (a : Pool) := piece B hc l₀ (β X) a.2.2.1 a.2.2.2.val
  let hit (a : Pool) := Finset.univ.filter (fun i : Fin k =>
    pruningPieceInterior (Cuts.cut o X κ hκ) (leaf i) ⊆ (C a).point '' intrinsicInterior (C a).model)
  let removed := (Finset.univ : Finset Pool).biUnion hit
  let kept := Finset.univ \ removed
  let es := kept.equivFin.symm
  let sel : Fin kept.card ↪ Fin k := ⟨fun i => (es i).val,fun _ _ he => es.injective (Subtype.ext he)⟩
  have hCover (a : Pool) : (hit a).card ≤ 18 := by
    let σ := a.2.2.1
    let v := a.2.2.2.val
    let N := nativeTuple B hc l₀ σ
    let hi := nativeTuple_injective B hc l₀ σ
    let hs := nativeTuple_simple B hc l₀ σ
    let hd := nativeTuple_disjoint B hc l₀ σ
    have hE := actual_pants_leaves_per_collision_carrier_le A T AC Cuts X κ o hκ leaf hleaf (C a)
      (pieceAt_region B hc l₀ N hi hs hd (β X) v) (hit a)
      (fun i hi => (Finset.mem_filter.mp hi).2)
    have hType := (mem_fixedTypeRoots (descriptor B hc l₀ (β X) σ)
      a.1.val.1.val a.1.val.2.1.val a.1.val.2.2.val v).mp a.2.2.2.property
    have hEuler := (C a).model.euler_eq
    rw [show (C a).model.genus = (descriptor B hc l₀ (β X) σ).genus v from
          pieceAt_genus B hc l₀ N hi hs hd (β X) v,
        show (C a).model.cusps = CutGraphData.cuspCount (descriptor B hc l₀ (β X) σ) v from
          pieceAt_cusps B hc l₀ N hi hs hd (β X) v,
        show (C a).model.boundaries = CutGraphData.degree (descriptor B hc l₀ (β X) σ) v from
          pieceAt_boundaries B hc l₀ N hi hs hd (β X) v,
        hType.1,hType.2.1,hType.2.2.1] at hEuler
    have h₁ := a.1.val.1.isLt
    have h₂ := a.1.val.2.1.isLt
    have h₃ := a.1.val.2.2.isLt
    omega
  have hremoved : removed.card ≤ 18 * Nat.card Pool := by
    calc
      _ ≤ ∑ a : Pool, (hit a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : Pool, 18 := Finset.sum_le_sum (fun a _ => hCover a)
      _ = _ := by simp [Nat.card_eq_fintype_card,mul_comm]
  have hProveBudget : (removed.card : ℝ≥0∞) ≤ sharpPantsCollisionDeletionMajorant A T AC β X S R := by
    have hRoot := actual_typed_root_pool_count_le A T AC X β 5 W
    have hCard : (removed.card : ℝ≥0∞) ≤ 18 * (Nat.card Pool : ℝ≥0∞) := by exact_mod_cast hremoved
    refine hCard.trans ?_
    simpa only [sharpPantsCollisionDeletionMajorant,Nat.cast_mul,Nat.cast_ofNat,mul_assoc, W] using
      mul_le_mul' (show (18 : ℝ≥0∞) ≤ 18 from le_rfl) hRoot
  have hSplit : k = kept.card + removed.card := by
    have hh := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) removed
    simpa [kept] using hh.symm
  refine ⟨kept.card,sel,?_,?_⟩
  · by_contra hFail
    obtain ⟨r,q,γ,hγ,c,hr,_,hBound,hStar,hGen,hType,i,hInc,_⟩ :=
      original_pants_selected_first_collision_sharp_cut A T AC Cuts o X κ hκ l RG hg leaf hleaf
        p hp hY S R hS hR hLen sel hFail
    obtain ⟨a,ha⟩ := sharp_collision_carrier_in_typed_pool A T AC Cuts β X q γ hγ c hr W
      hBound hStar hGen hType
    have hHit : sel i ∈ hit a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hInc.trans ha.subset⟩
    have hRem : sel i ∈ removed :=
      Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hHit⟩
    exact (Finset.mem_sdiff.mp (es i).property).2 hRem
  · have hEq : (k : ℝ≥0∞) = (kept.card : ℝ≥0∞) + (removed.card : ℝ≥0∞) := by
      exact_mod_cast hSplit
    exact hEq.le.trans (add_le_add le_rfl hProveBudget)


open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut

variable {SB : SourceBundle A AC.complete_domain} (W₀ : ClassicalWPSource SB)
  (S₀ : ClassicalBorderedSlices W₀)

include S₀ in
/-- The same sharp-window budget is Borel on the original WP moduli space. -/
theorem sharp_pants_collision_deletion_majorant_measurable
    (hg : 4 ≤ g) (hs : WP.Stable g n)
    (hLabels : SourceLabelsAgree A AC.complete_domain β W₀ hs) (S R : ℝ) :
    Measurable (fun Y => sharpPantsCollisionDeletionMajorant A T AC β Y S R) := by
  unfold sharpPantsCollisionDeletionMajorant
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro t _
  exact actual_fixed_type_marked_count_measurable A T AC β W₀ S₀ hs hLabels
    (by intro h; have hh := congrArg Prod.fst h; omega)
    (by intro h; have hh := congrArg Prod.fst h; omega) _ _ _ _

include S₀ in
/-- Formula (S.12) at the exact source window pays a negligible expected
cost for deleting all nonisolated original pants. -/
theorem sublinear_sharp_pants_collision_deletion_majorant_isLittleO
    {ι : Type*} {ℓ : Filter ι} (gs ns : ι → ℕ)
    (hg : Tendsto gs ℓ atTop) (hn : Tendsto ns ℓ atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) ℓ (𝓝 0))
    (b : ∀ i (Y : G.Moduli (gs i) (ns i) (fun _ => 0)),
      Fin (ns i) ≃ ParabolicCuspClass (chosenSourceLift (A.model (gs i) (ns i) Y).surface).group)
    (hLabels : ∀ i hs, SourceLabelsAgree A AC.complete_domain (b i) W₀ hs)
    (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) :
    (∀ᶠ i in ℓ, (∫⁻ Y, sharpPantsCollisionDeletionMajorant A T AC (b i) Y S R
      ∂wpProbability G (gs i) (ns i)) ≠ ⊤) ∧
    ((fun i => (∫⁻ Y, sharpPantsCollisionDeletionMajorant A T AC (b i) Y S R
      ∂wpProbability G (gs i) (ns i)).toReal) =o[ℓ] (fun i => (ns i : ℝ) ^ 2 / (gs i : ℝ))) := by
  exact sublinear_typed_root_pool_majorant_isLittleO A T AC W₀ S₀ gs ns hg hn hd b hLabels
    5 (4*S+8*R+1) (by positivity) (18 * (5 : ℕ).factorial)
    (fun i Y => sharpPantsCollisionDeletionMajorant A T AC (b i) Y S R)
    (Filter.Eventually.of_forall (fun _ _ => le_rfl))

end WP.V5.Stage1.FixedEnergy
