import Papers.WP.Proof.Local.TwoCarrierTypedOuter.AllTypes

/-! A fixed finite support for the original ordered physical types. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.Stage1.PairTypedOuter
open WP.External WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.CutSlot WP.V5.Local.SupportConjugation WP.V5.RawFibre
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.PairTypedSigned WP.V5.Stage1.PairTypedWP
open WP.V5.Stage1.PairTypeEvent WP.V5.Stage1.PairSigned WP.V5.Stage1.GlobalPairWP
open WP.V5.Stage1.PhysicalPairCut WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.DisjointSourceWindow
open WP.Geometry.HyperbolicCusps

/-- The six ordered root coordinates bounded by the original physical cap. -/
def orderedPhysicalTypeBox (M : ℕ) : Finset OrderedPairType :=
  Finset.univ.image (fun t :
    Fin (M+3) × Fin (M+3) × (Fin 2 → Fin (M+3)) × (Fin 2 → Fin (M+3)) =>
    (t.1.val,t.2.1.val,(fun i => (t.2.2.1 i).val),(fun i => (t.2.2.2 i).val)))

private theorem mem_orderedPhysicalTypeBox {M : ℕ} (t : OrderedPairType)
    (h0 : 2*t.2.2.1 0+t.2.2.2 0+t.1 ≤ M+2)
    (h1 : 2*t.2.2.1 1+t.2.2.2 1+t.2.1 ≤ M+2) :
    t ∈ orderedPhysicalTypeBox M := by
  have ha (i : Fin 2) : t.2.2.1 i < M+3 := by
    fin_cases i
    · change t.2.2.1 0 < M+3
      omega
    · change t.2.2.1 1 < M+3
      omega
  have hb (i : Fin 2) : t.2.2.2 i < M+3 := by
    fin_cases i
    · change t.2.2.2 0 < M+3
      omega
    · change t.2.2.2 1 < M+3
      omega
  exact Finset.mem_image.mpr
    ⟨(⟨t.1,by omega⟩,⟨t.2.1,by omega⟩,(fun i => ⟨t.2.2.1 i,ha i⟩),(fun i => ⟨t.2.2.2 i,hb i⟩)),
      Finset.mem_univ _,by rcases t with ⟨k0,k1,g,a⟩; rfl⟩

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {SB : SourceBundle A hcA}

private theorem original_typed_NN_zero_off_physical_budget {g n : ℕ} (hs : WP.Stable g n)
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k → PSL2) → ℝ≥0∞) (hq : Measurable q)
    (t : OrderedPairType) (ht : t ∉ orderedPhysicalTypeBox (pairRootCap R S j k))
    (X : G.Moduli g n (fun _ => 0)) :
    originalTypedPairSum (SB := SB) A hcA β hs t.1 t.2.1 t.2.2.1 t.2.2.2 R S j k f q X = 0 := by
  rw [original_typed_NN_eq_mass]
  let B := A.model g n X
  let hc := hcA g n X
  let h := SB.regularity g n hs X
  let l := chosenSourceLift B.surface
  let SP := FinitePrimitive.originalSupportingPieces B hc l
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  let K (YZ : CarrierImage B hc SP × CarrierImage B hc SP) :=
    physicalProduct B hc h SP SP R S j k f q YZ
  let O (YZ : CarrierImage B hc SP × CarrierImage B hc SP) :=
    BarePhysicalPairType B hc l (β X) t.1 t.2.1 t.2.2.1 t.2.2.2 SP SP YZ
  have hz (YZ) : (if O YZ then K YZ else 0) = 0 := by
    by_cases ho : O YZ
    · rw [ite_eq_left ho]
      by_contra hn
      obtain ⟨r,kap,hi,hSimp,hDisj,roots,hRoots,hCover,hMatches,h0,h1,hImages⟩ := ho
      let D := cutData B hc l kap hi hSimp hDisj (β X)
      have hBound := (nonzero_physical_root_eligible B hc l (β X) kap hi hSimp hDisj
        h roots hRoots hCover SP SP YZ hImages R S hR hS j k f hf q hq hn).2.1
      have hbc0 : D.boundaryCount (roots 0) = t.2.2.2 0 + t.1 := by
        rw [carrier_boundaryCount D (roots 0) (Fintype.equivFinOfCardEq h0).symm,(hMatches 0).2]
      have hbc1 : D.boundaryCount (roots 1) = t.2.2.2 1 + t.2.1 := by
        rw [carrier_boundaryCount D (roots 1) (Fintype.equivFinOfCardEq h1).symm,(hMatches 1).2]
      have b0 := hBound 0
      have b1 := hBound 1
      change 2*D.genus (roots 0) + D.boundaryCount (roots 0) ≤ _ at b0
      change 2*D.genus (roots 1) + D.boundaryCount (roots 1) ≤ _ at b1
      rw [hbc0,(hMatches 0).1] at b0
      rw [hbc1,(hMatches 1).1] at b1
      exact ht (mem_orderedPhysicalTypeBox t (by omega) (by omega))
    · exact ite_eq_right ho
  change (∑' YZ : CarrierImage B hc SP × CarrierImage B hc SP, if O YZ then K YZ else 0) = 0
  simp only [hz,tsum_zero]

/-- Original signed ordered conditional values outside the single physical
cap vanish before taking their WP expectation. -/
theorem original_typed_signed_zero_off_physical_budget {g n : ℕ} (hs : WP.Stable g n)
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (t : OrderedPairType) (ht : t ∉ orderedPhysicalTypeBox (pairRootCap R S j k))
    (X : G.Moduli g n (fun _ => 0)) :
    originalTypedSignedPairSum (SB := SB) A hcA β hs t.1 t.2.1 t.2.2.1 t.2.2.2 R S j k
      (extendWindowTest f.val) (extendWindowTest q.val) X = 0 := by
  have hf0 : Measurable (fun a => ENNReal.ofReal (extendWindowTest f.val a)) :=
    (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
  have hq0 : Measurable (fun a => ENNReal.ofReal (extendWindowTest q.val a)) :=
    (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal
  have hf1 : Measurable (fun a => ENNReal.ofReal (-extendWindowTest f.val a)) :=
    (measurable_extendWindowTest f.val f.property.1).neg.ennreal_ofReal
  have hq1 : Measurable (fun a => ENNReal.ofReal (-extendWindowTest q.val a)) :=
    (measurable_extendWindowTest q.val q.property.1).neg.ennreal_ofReal
  have h (p : (Fin j → PSL2) → ℝ≥0∞) (hp : Measurable p)
      (q' : (Fin k → PSL2) → ℝ≥0∞) (hq' : Measurable q') :=
    original_typed_NN_zero_off_physical_budget (SB := SB) hs β R S hR hS j k p hp q' hq' t ht X
  rw [original_typed_signed_parts A hcA β hs t.1 t.2.1 t.2.2.1 t.2.2.2 R S hR hS j k f q X,
    h _ hf0 _ hq0,h _ hf0 _ hq1,h _ hf1 _ hq0,h _ hf1 _ hq1]
  simp

end WP.V5.Stage1.PairTypedOuter
