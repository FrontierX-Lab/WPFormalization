import Papers.WP.Proof.Critical.DisjointPants.Complete
import Papers.WP.Proof.Critical.OriginalIntersections.Whole

/-! The FULL ordered pants pairs split into disjoint pairs and actual
intersecting simple pairs. No collar restriction or probabilistic field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.PantsUI
open Set MeasureTheory WP.External WP.RandomGeometry WP.Critical
open WP.V5.Critical
open scoped _root_.Topology ENNReal
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}

lemma full_windowCount_eq_disjoint_card (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (r : ℕ) :
    DisjointPants.windowCount T X L (fun _ : Fin r => Ioc 0 L)=
      Nat.card (DisjointPants.OrderedTuple T (r:=r) X L) := by
  let e : {γ : DisjointPants.OrderedTuple T (r:=r) X L //
      ∀i,H.length (γ.val.val i) ∈ Ioc 0 L} ≃ DisjointPants.OrderedTuple T (r:=r) X L := {
    toFun γ:=γ.val
    invFun γ:=⟨γ,fun i => ⟨H.length_pos _,
      ((H.mem_shortPlanar X 2 L _).mp (γ.val.property.2 i)).1⟩⟩
    left_inv γ:=Subtype.ext rfl
    right_inv _:=rfl }
  change Nat.card _=Nat.card _
  exact Nat.card_congr e

lemma intersecting_pants_pairs_le_actual_simple_pairs
    (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    (Nat.card {γ : H.OrderedPlanarTuple X 2 L 2 //
      ¬∀ i j,i ≠ j → T.disjoint (γ.val i) (γ.val j)} : ℝ≥0∞) ≤
      allShortIntersectingSimpleTupleCount T X 2 L := by
  classical
  let f : {γ : H.OrderedPlanarTuple X 2 L 2 //
      ¬∀ i j,i ≠ j → T.disjoint (γ.val i) (γ.val j)} →
      ShortIntersectingSimpleTuple T X 2 L := fun γ =>
    ⟨γ.val.val,γ.val.property.1,fun i => by
      obtain ⟨_hL,U,hU,_hcard⟩ := (H.mem_shortPlanar X 2 L _).mp (γ.val.property.2 i)
      exact H.planar_simple _ U hU,
      fun i => ((H.mem_shortPlanar X 2 L _).mp (γ.val.property.2 i)).1,γ.property⟩
  have hf : Function.Injective f := by
    intro a b h
    have hv := congrArg (fun γ : ShortIntersectingSimpleTuple T X 2 L => γ.val) h
    change a.val.val=b.val.val at hv
    exact Subtype.ext (Subtype.ext hv)
  have h := ENNReal.tsum_comp_le_tsum_of_injective hf
    (fun _ : ShortIntersectingSimpleTuple T X 2 L => (1:ℝ≥0∞))
  change _ ≤ ∑' _ : ShortIntersectingSimpleTuple T X 2 L,(1:ℝ≥0∞)
  simpa only [Function.comp_def,tsum_fintype,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card] using h

lemma pants_square_bounds (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    (H.pantsCount X L : ℝ≥0∞)+
        (DisjointPants.windowCount T X L (fun _ : Fin 2 => Ioc 0 L) : ℝ≥0∞) ≤
      (H.pantsCount X L : ℝ≥0∞)^2 ∧
    (H.pantsCount X L : ℝ≥0∞)^2 ≤
      (H.pantsCount X L : ℝ≥0∞)+
        (DisjointPants.windowCount T X L (fun _ : Fin 2 => Ioc 0 L) : ℝ≥0∞)+
        allShortIntersectingSimpleTupleCount T X 2 L := by
  classical
  let p : H.OrderedPlanarTuple X 2 L 2 → Prop :=
    fun γ => ∀i j,i ≠ j → T.disjoint (γ.val i) (γ.val j)
  have hs := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum,H.orderedPantsTuple_card] at hs
  have halg (N : ℕ) : (N:ℝ≥0∞)^2=(N:ℝ≥0∞)+(N.descFactorial 2:ℝ≥0∞) := by
    cases N with
    | zero => norm_num
    | succ N => simp [Nat.descFactorial_succ,pow_two];ring
  have he : (H.pantsCount X L : ℝ≥0∞)^2=
      (H.pantsCount X L : ℝ≥0∞)+
        (DisjointPants.windowCount T X L (fun _ : Fin 2 => Ioc 0 L) : ℝ≥0∞)+
        (Nat.card {γ : H.OrderedPlanarTuple X 2 L 2 // ¬p γ} : ℝ≥0∞) := by
    rw [halg,← hs,Nat.cast_add,full_windowCount_eq_disjoint_card]
    change (H.pantsCount X L:ℝ≥0∞)+(Nat.card {a // p a}+Nat.card {a // ¬p a}:ℝ≥0∞)=_
    exact (add_assoc _ _ _).symm
  constructor
  · rw [he]
    exact le_add_right le_rfl
  · rw [he]
    exact add_le_add le_rfl (intersecting_pants_pairs_le_actual_simple_pairs T X L)

end WP.V5.Stage1.PantsUI
