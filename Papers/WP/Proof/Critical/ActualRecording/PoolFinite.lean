import Papers.WP.Proof.Critical.ActualRecording.GlobalPool

/-! Finiteness and an explicit spectrum-size code for the FULL literal pool.
No finite record list or fibre bound is an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
universe u v w z
namespace WP.V5.Stage1.GlobalRecording
open Set WP.External WP.Critical WP.Critical.ShortConfiguration
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r : ℕ} (W C : ℝ) (X : G.Moduli g n (fun _ => 0))

instance cutWindowFinite (o : T.Orbit g n r) : Finite (CutWindow T o W X) := by
  let f : CutWindow T o W X → (Fin r → ↥(H.shortPrimitive X W)) :=
    fun κ i => ⟨κ.val i,(H.mem_shortPrimitive X W _).mpr (κ.property.2.2 i)⟩
  exact Finite.of_injective f (fun a b h => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun h i)))

instance cutWindowFintype (o : T.Orbit g n r) : Fintype (CutWindow T o W X) := Fintype.ofFinite _

/-- Forgetting the orbit loses no information: its original partition is
unique. The vertex code uses the true connected-cut bound r+1. -/
def recordCode (a : RootRecord T r W C X) :
    (Fin r → ↥(H.shortPrimitive X W)) × Fin (r+1) :=
  (fun i => ⟨a.2.1.val i,(H.mem_shortPrimitive X W _).mpr (a.2.1.property.2.2 i)⟩,
    ⟨a.2.2.val.val,lt_of_lt_of_le a.2.2.val.isLt
      (WP.V5.Stage1.CarrierCut.connected_components_le (T.cut a.1) (T.cut_connected a.1))⟩)

lemma recordCode_injective : Function.Injective (recordCode T W C X (r:=r)) := by
  rintro ⟨o,κ,c⟩ ⟨p,τ,d⟩ he
  have hκτ : κ.val=τ.val := funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst he) i)
  obtain ⟨q,_hq,huniq⟩ := T.orbit_partition X κ.val (T.orbit_injective o X κ.val κ.property.1)
    (T.orbit_simple o X κ.val κ.property.1) (T.orbit_disjoint o X κ.val κ.property.1)
  have hop : o=p := (huniq o κ.property.1).trans
    (huniq p (hκτ.symm ▸ τ.property.1)).symm
  subst p
  have ht : κ=τ := Subtype.ext hκτ
  subst τ
  have hn : c.val.val=d.val.val :=
    congrArg (fun q : Fin (r+1) => q.val) (congrArg Prod.snd he)
  have hcd : c=d := Subtype.ext (Fin.ext hn)
  subst d
  rfl

instance rootRecordFinite : Finite (RootRecord T r W C X) :=
  Finite.of_injective (recordCode T W C X) (recordCode_injective T W C X)

instance rootRecordFintype : Fintype (RootRecord T r W C X) := Fintype.ofFinite _

instance globalPoolFintype (K : ℕ) : Fintype (GlobalPool T K W C X) := inferInstanceAs (Fintype (Sigma _))

/-- Explicit full-pool size code, valid for all g,n and all displayed lengths.
It counts literal records, rather than assuming a bounded list of shapes. -/
theorem rootRecord_card_le : Fintype.card (RootRecord T r W C X) ≤
    (H.shortPrimitive X W).card^r * (r+1) := by
  have h := Fintype.card_le_of_injective (recordCode T W C X (r:=r))
    (recordCode_injective T W C X (r:=r))
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using h

theorem globalPool_card_le (K : ℕ) : Fintype.card (GlobalPool T K W C X) ≤
    ∑ r : PositiveCutSize K, (H.shortPrimitive X W).card^r.val.val * (r.val.val+1) := by
  rw [Fintype.card_sigma]
  exact Finset.sum_le_sum fun r _ => rootRecord_card_le T W C X

/-- Named graph shapes with one marked vertex, before genus/cusp allocation.
Both sides of every loop are present in the original edgeVertex function. -/
abbrev MarkedShape (r : ℕ) := Σ q : {q : Fin (r+2) // 1 ≤ q.val},
  CutSkeleton r q.val.val × Fin q.val.val

/-- Every actual marked cut has its literal named shape in this finite
catalogue; no graph embedding or tuple recording is assumed as source data. -/
def actualMarkedShape (a : RootRecord T r W C X) : MarkedShape r := by
  let D := T.cut a.1
  have hq := WP.V5.Stage1.CarrierCut.connected_components_le D (T.cut_connected a.1)
  have hp := CutGraphData.components_pos_of_connected D (T.cut_connected a.1)
  let q : {q : Fin (r+2) // 1 ≤ q.val} := ⟨⟨D.components,by omega⟩,hp⟩
  exact ⟨q,⟨CutGraphData.actualSkeleton D,a.2.2.val⟩⟩

/-- The source's finite SHAPE statement has a bound independent of g,n,X. -/
theorem markedSkeleton_card_le (r q : ℕ) :
    Fintype.card (CutSkeleton r q × Fin q) ≤ q^(2*r+1) := by
  have hi : Function.Injective (fun S : CutSkeleton r q => S.edgeVertex) := by
    rintro ⟨a⟩ ⟨b⟩ h
    cases h
    rfl
  have hc := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] at hc
  rw [Fintype.card_prod,Fintype.card_fin,pow_succ]
  have hp : q^(r*2)=q^(2*r) := by rw [Nat.mul_comm r 2]
  exact Nat.mul_le_mul_right q (hc.trans_eq hp)

theorem markedShape_card_le (r : ℕ) : Fintype.card (MarkedShape r) ≤
    ∑ q : {q : Fin (r+2) // 1 ≤ q.val}, q.val.val^(2*r+1) := by
  rw [Fintype.card_sigma]
  exact Finset.sum_le_sum fun q _ => markedSkeleton_card_le r q.val.val

/-- Root genus/cusps/degrees are bounded by their OWN exact cut complexity;
no bound on the unmarked external genus/cusps is introduced. -/
theorem root_type_budget (o : T.Orbit g n r) (c : RootVertex T o C) :
    2*(T.cut o).genus c.val + CutGraphData.cuspCount (T.cut o) c.val +
      CutGraphData.degree (T.cut o) c.val ≤ Nat.ceil C + 2 := by
  have hs := T.cut_stable o c.val
  rw [CutGraphData.boundaryCount_eq] at hs
  have hb : complexity ((T.cut o).genus c.val) ((T.cut o).boundaryCount c.val) ≤ Nat.ceil C := by
    exact_mod_cast c.property.1.trans (Nat.le_ceil C)
  rw [CutGraphData.boundaryCount_eq] at hb
  unfold Stable complexity at *
  omega

end WP.V5.Stage1.GlobalRecording
