import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNativeNearCapOmission
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NearbyIntrinsicFrickeBall
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.PhysicalCapCutoffExhaustion
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeArea

/-! A genuine nearby original cap has a retained probe on the same waist
class even when the initial interior probe is arbitrarily deep. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open Set Metric Filter
open scoped Classical UpperHalfPlane MatrixGroups ENNReal
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.V5.Local.WindowGroup WP.V5.Local.WordGraphBorel

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  {j : ℕ} {hsRef : WP.Stable 0 (j+3)} (ref : ClassicalWPTypeSource SB 0 (j+3) hsRef)
  (Z : Set (Fin (j+3))) (σ : Set (TotalModuli ref.referencePeripheral Z))

local notation "R" => ref.referencePeripheral
local notation "accepts" => fun p : WaistSideRoot => groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p)

/-- The literal same-surface near-waist event specifies the true fixed-size
finite planar side and its Fricke mark without a restriction on its probe. -/
abbrev nativeNearbyAcceptedWaist := nativeNearbyCapWaist (groupInIntrinsicFrickeScreen R Z σ) j

theorem nearby_intrinsic_fricke_probe_of_native_accepted_waist
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (d L t r ε : ℝ)
    (ht : 0 ≤ t) (hε : 0 < ε) (hLog : ε ≤ Real.log 2) (a : PSL2)
    (h : nativeNearbyAcceptedWaist ref Z σ d L r Γ a) :
    ∃ b : PSL2, nearbyIntrinsicFrickeWaist R Z σ (j+2) d L t r ε Γ b ∧ cuspConjugate Γ a b := by
  obtain ⟨⟨_,_,_,_,u,huR,huA⟩, x,p,hRoot,hPrim,hSimple,hSep,hLen,hC,hArea,hFr⟩ := h
  have hPair : p.val.1 = (Γ,a) := congrArg Prod.fst hRoot
  have hG : p.val.1.1 = Γ := congrArg Prod.fst hPair
  have ha : p.val.1.2 = a := congrArg Prod.snd hPair
  let lp : SL2Lift (Deck p.val.1.1) := hG.symm ▸ l
  let lc := WP.V5.Stage1.CoherentLift.classicalLift (waistSideGroup p).val.group (waistSideGroup p).property.2
  obtain ⟨N,hN⟩ := Filter.Eventually.exists (eventually_not_groupDeepCusp (waistSideGroup p) lc p.val.2)
  have hS : intrinsicFrickeScreenedSide R Z σ (j+2) d L (N : ℝ) p :=
    ⟨⟨hPrim,hSimple,hSep,hLen,hC,hArea.trans_ne ENNReal.ofReal_ne_top,hN⟩,hFr⟩
  obtain ⟨b,⟨q,hq,⟨⟨hpq,hsq,hSepq,hLenq,hCq,hAreaq,_⟩,hFrq⟩,v,⟨hvA,hvR⟩,hvDist⟩,hClass⟩ :=
    nearby_intrinsic_fricke_probe_of_original_cap R Z σ (j+2) d L (N : ℝ) r ε (Nat.cast_nonneg N)
      hε hLog p lp hS u (ha.symm ▸ huA) huR
  have hqG : q.val.1.1 = Γ := (congrArg Prod.fst hq).trans hG
  have hqb : q.val.1.2 = b := congrArg Prod.snd hq
  let lq : SL2Lift (Deck q.val.1.1) := hqG.symm ▸ l
  have hDepth : ¬waistSideDeepCusp q t := by
    intro deep
    have hv : v ∈ translatedAxis q.val.1.1 q.val.1.2 := by
      refine mem_iUnion.mpr ⟨1, v, hqb.symm ▸ hvA, ?_⟩
      simp only [Subgroup.coe_one,one_smul]
    have hLower := standard_cusp_waist_distance_lower q q.val.1.1 le_rfl lq hsq t ht v q.val.2 hv deep
    rw [dist_comm] at hLower
    exact (not_lt_of_ge hLower) (hvDist.trans_le hLog)
  refine ⟨b,⟨q,Prod.ext hqG hqb,⟨⟨hpq,hsq,hSepq,hLenq,hCq,hAreaq,hDepth⟩,hFrq⟩,
    v,⟨hvA,hvR⟩,hvDist⟩,?_⟩
  rwa [←hG,←ha]

/-- The fixed-type true nearby count chooses one original unoriented waist
for each nearby cap with accepted physical Fricke moduli. -/
abbrev nativeNearbyAcceptedCapCount := nativeNearbyCapCount (groupInIntrinsicFrickeScreen R Z σ) j

theorem native_nearby_accepted_cap_count_eq_intrinsic_screen
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (d L t r ε : ℝ)
    (ht : 0 ≤ t) (hε : 0 < ε) (hLog : ε ≤ Real.log 2) :
    nativeNearbyAcceptedCapCount ref Z σ d L r Γ =
      (nearbyIntrinsicFrickeWaistCount R Z σ (j+2) d L t r ε Γ : ℝ≥0∞) := by
  let N := nearbyIntrinsicFrickeWaistCount R Z σ (j+2) d L t r ε Γ
  change nativeNearbyAcceptedCapCount ref Z σ d L r Γ = (N : ℝ≥0∞)
  unfold nativeNearbyAcceptedCapCount nativeNearbyCapCount
  apply le_antisymm
  · apply iSup_le
    intro m
    split_ifs with hm
    · obtain ⟨a,ha,hD⟩ := hm
      have hb (i : Fin m) := nearby_intrinsic_fricke_probe_of_native_accepted_waist ref Z σ Γ l
        d L t r ε ht hε hLog (a i) (ha i)
      choose b hs hClass using hb
      exact_mod_cast (le_nearbyIntrinsicFrickeWaistCount_iff R Z σ (j+2) d L t r ε Γ m).mpr
        ⟨b,hs,cuspConjugate_pairwise_of_matches a b hClass hD⟩
    · exact zero_le
  · obtain ⟨a,ha,hD⟩ := (le_nearbyIntrinsicFrickeWaistCount_iff R Z σ (j+2) d L t r ε Γ N).mp le_rfl
    have hFam : ∃ a : Fin N → PSL2, (∀ i, nativeNearbyAcceptedWaist ref Z σ d L r Γ (a i)) ∧
        Pairwise fun i q => ¬cuspConjugate Γ (a i) (a q) := by
      refine ⟨a,fun i => ?_,hD⟩
      obtain ⟨p,hp,hS,u,⟨huA,huR⟩,_⟩ := ha i
      have hG : p.val.1.1 = Γ := congrArg Prod.fst hp
      let lp : SL2Lift (Deck p.val.1.1) := hG.symm ▸ l
      have hArea := actual_intrinsic_fricke_screen_side_area j ref Z σ p lp d L t hS
      obtain ⟨⟨hPrim,hSimple,hSep,hLen,hC,_,_⟩,hFr⟩ := hS
      have hAx := p.property.2.1
      refine ⟨?_,p.val.2,p,Prod.ext hp rfl,hPrim,hSimple,hSep,hLen,hC,hArea,hFr⟩
      rw [hp] at hPrim hAx hSimple hLen
      exact ⟨hPrim,hAx,hSimple,hLen,u,huR,huA⟩
    apply le_iSup_of_le N
    rw [ite_eq_left hFam]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
