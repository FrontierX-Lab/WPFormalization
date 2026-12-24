import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFoldedQuotientRadials
import Papers.WP.Proof.RandomGeometry.V5BCNative.PairedSideTree

/-! The actual finite quotient has a tree of original positive polygons and
retained cusp pieces after the two radial sides at each retained cusp pair. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Side" => ActualOriginQuotientDirectedSide S i

/-- All positive sides and only the base side at a retained cusp. -/
def ActualOriginReducedSide : Side → Prop
  | (.inl _,_) => True
  | (.inr _,k) => k = 0

private theorem actual_origin_nonreduced_side_same_owner
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (h : ActualOriginGenericLabelledGeometry S) (s : Side)
    (hs : ¬ActualOriginReducedSide S i s) :
    (actualOriginQuotientSideMate S i hf s).1 = s.1 ∧
      ¬ActualOriginReducedSide S i (actualOriginQuotientSideMate S i hf s) := by
  rcases s with ⟨t,k⟩
  rcases t with t | t
  · exact (hs trivial).elim
  · have hm := actual_origin_quotient_retained_radials_are_mutual_mates S i hf h t
    let z : Cell := .inr t
    fin_cases k
    · exact (hs rfl).elim
    · change (actualOriginQuotientSideMate S i hf (z,1)).1 = z ∧
        ¬ActualOriginReducedSide S i (actualOriginQuotientSideMate S i hf (z,1))
      rw [hm.1]
      exact ⟨rfl,show (2 : Fin 3) ≠ 0 by decide⟩
    · change (actualOriginQuotientSideMate S i hf (z,2)).1 = z ∧
        ¬ActualOriginReducedSide S i (actualOriginQuotientSideMate S i hf (z,2))
      rw [hm.2]
      exact ⟨rfl,show (1 : Fin 3) ≠ 0 by decide⟩

private theorem actual_origin_quotient_mate_preserves_reduced_side
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (h : ActualOriginGenericLabelledGeometry S) (s : Side)
    (hs : ActualOriginReducedSide S i s) :
    ActualOriginReducedSide S i (actualOriginQuotientSideMate S i hf s) := by
  by_contra hm
  have hn := (actual_origin_nonreduced_side_same_owner S i hf h _ hm).2
  rw [actual_origin_quotient_side_mate_involutive S i hf s] at hn
  exact hn hs

/-- The actual physical mate restricted to the sides of the reduced tree. -/
def actualOriginReducedSideMate
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (h : ActualOriginGenericLabelledGeometry S) :
    {s : Side // ActualOriginReducedSide S i s} → {s : Side // ActualOriginReducedSide S i s}
  | ⟨s,hs⟩ => ⟨actualOriginQuotientSideMate S i hf s,
      actual_origin_quotient_mate_preserves_reduced_side S i hf h s hs⟩

/-- The reduced actual matching is an involution. -/
theorem actual_origin_reduced_side_mate_involutive
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (h : ActualOriginGenericLabelledGeometry S) :
    Function.Involutive (actualOriginReducedSideMate S i hf h) :=
  fun s => Subtype.ext (actual_origin_quotient_side_mate_involutive S i hf s.val)

/-- The graph on the original positive triangles and retained cusp pieces. -/
def actualOriginReducedQuotientGraph
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (h : ActualOriginGenericLabelledGeometry S) : SimpleGraph Cell :=
  pairedSideGraph (fun s => s.val.1) (actualOriginReducedSideMate S i hf h)
    (actual_origin_reduced_side_mate_involutive S i hf h)

private def actualOriginReducedSideEquiv :
    {s : Side // ActualOriginReducedSide S i s} ≃
      (ActualOriginPositiveFanCell S i × Fin 3) ⊕ ActualOriginNullFanCell S i where
  toFun s := match s.val with
    | (.inl p,k) => .inl (p,k)
    | (.inr p,_) => .inr p
  invFun
    | .inl p => ⟨(.inl p.1,p.2),trivial⟩
    | .inr p => ⟨(.inr p,0),rfl⟩
  left_inv := by
    rintro ⟨⟨t,k⟩,ht⟩
    rcases t with t | t
    · rfl
    · have hk : k = 0 := ht
      subst k
      rfl
  right_inv := by rintro (p|p) <;> rfl

private theorem actual_origin_reduced_null_fiber_card
    (h : ActualOriginGenericLabelledGeometry S) (j : {j : Fin n // j ≠ i}) :
    Nat.card {ab : ℝ × ℝ // AdjacentKleinFanPair
      (actualOriginNullContactAbscissas Γ (S.atlas.scaling (S.labels i))
        (S.atlas.scaling (S.labels j))
        (actualOriginRetainedSupportCoefficient S i j)) ab.1 ab.2 ∧ ab.1 ∈ Ico 0 1} = 1 := by
  let _ := S.discrete
  let _ := S.free
  let P := S.atlas.scaling (S.labels i)
  let Q := S.atlas.scaling (S.labels j)
  let p := S.atlas.generator (S.labels i)
  let f := S.atlas.generator (S.labels j)
  have hr := actual_origin_retained_support_coefficient_spec S i j
  have hm := actual_origin_null_fan_period_valence Γ P Q p f
    (atlas_generator_primitive Γ S.atlas (S.labels i))
    (atlas_generator_signed_frame Γ S.atlas (S.labels i))
    (atlas_generator_signed_frame Γ S.atlas (S.labels j)) _ hr.1 hr.2.2
  have hv := (actual_origin_generic_labelled_fan_exact_valences S i h).2 j
  rw [actualOriginRetainedPeriodValence] at hv
  let E := actualOriginNullContactAbscissas Γ P Q (actualOriginRetainedSupportCoefficient S i j)
  change Nat.card ↥{ab : ℝ × ℝ | AdjacentKleinFanPair E ab.1 ab.2 ∧ ab.1 ∈ Ico 0 1} = 1
  simpa only [AdjacentKleinFanPair,and_assoc,Set.mem_ofPred_eq] using hm.trans hv

private theorem actual_origin_reduced_side_count
    (hn : 3 ≤ n)
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (hArea : let _ := S.discrete
             let _ := S.free
             (OrbitSurface.area Γ univ).toReal = 2 * Real.pi * ((n : ℝ) - 2))
    (h : ActualOriginGenericLabelledGeometry S) :
    Nat.card {s : Side // ActualOriginReducedSide S i s} + 2 = 2 * Nat.card Cell := by
  classical
  let _ : Finite Cell := actual_origin_quotient_fan_cells_finite S i
  let _ : Finite (ActualOriginPositiveFanCell S i) :=
    Finite.of_injective (Sum.inl : ActualOriginPositiveFanCell S i → Cell) Sum.inl_injective
  let _ : Finite (ActualOriginNullFanCell S i) :=
    Finite.of_injective (Sum.inr : ActualOriginNullFanCell S i → Cell) Sum.inr_injective
  let _ : Fintype {j : Fin n // j ≠ i} := Fintype.ofFinite _
  have hBase : Nat.card {j : Fin n // j ≠ i} + 1 = n := by
    simpa only [Finite.card_option,Nat.card_fin] using Nat.card_congr (Equiv.optionSubtypeNe i)
  have hNull : Nat.card (ActualOriginNullFanCell S i) = n - 1 := by
    let F (j : {j : Fin n // j ≠ i}) := {ab : ℝ × ℝ // AdjacentKleinFanPair
      (actualOriginNullContactAbscissas Γ (S.atlas.scaling (S.labels i)) (S.atlas.scaling (S.labels j))
        (actualOriginRetainedSupportCoefficient S i j)) ab.1 ab.2 ∧ ab.1 ∈ Ico 0 1}
    let _ : ∀ j, Finite (F j) := fun j =>
      (Nat.card_pos_iff.mp (by rw [actual_origin_reduced_null_fiber_card S i h j]; decide)).2
    change Nat.card (Sigma F) = _
    rw [Nat.card_sigma]
    have hF (j : {j : Fin n // j ≠ i}) : Nat.card (F j) = 1 :=
      actual_origin_reduced_null_fiber_card S i h j
    simp only [hF,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    rw [←Nat.card_eq_fintype_card]
    have hSub := congrArg (fun a : ℕ => a - 1) hBase
    simpa only [Nat.add_sub_cancel,Nat.cast_id] using hSub
  have hTotal := actual_origin_quotient_fan_genus_zero_card S i (by omega) hf hArea
  have hSum : Nat.card Cell =
      Nat.card (ActualOriginPositiveFanCell S i) + Nat.card (ActualOriginNullFanCell S i) := Nat.card_sum
  rw [Nat.card_congr (actualOriginReducedSideEquiv S i),Nat.card_sum,Nat.card_prod,Nat.card_fin]
  omega

private theorem actual_origin_reduced_quotient_graph_connected
    (hn : 3 ≤ n)
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (hArea : let _ := S.discrete
             let _ := S.free
             (OrbitSurface.area Γ univ).toReal = 2 * Real.pi * ((n : ℝ) - 2))
    (h : ActualOriginGenericLabelledGeometry S) :
    (actualOriginReducedQuotientGraph S i hf h).Connected := by
  let G := actualOriginReducedQuotientGraph S i hf h
  have hCard := actual_origin_quotient_fan_genus_zero_card S i (by omega) hf hArea
  have hnE : Nonempty Cell := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card Cell)).1
  have hStep (s t : ActualOriginLiftedFanCell S i) (hStep : ActualOriginLiftedFanStep S i s t) :
      G.Reachable s.1 t.1 := by
    by_cases he : s.1 = t.1
    · rw [he]
    obtain ⟨k,l,hm⟩ := actual_origin_quotient_mate_covers_lifted_step S i hf s t hStep
    have hRed : ActualOriginReducedSide S i (s.1,k) := by
      by_contra hBad
      have hSame := (actual_origin_nonreduced_side_same_owner S i hf h (s.1,k) hBad).1
      rw [hm] at hSame
      exact he hSame.symm
    apply SimpleGraph.Adj.reachable
    change s.1 ≠ t.1 ∧ ∃ d : {q : Side // ActualOriginReducedSide S i q},
      d.val.1 = s.1 ∧ (actualOriginReducedSideMate S i hf h d).val.1 = t.1
    exact ⟨he,⟨(s.1,k),hRed⟩,rfl,congrArg Prod.fst hm⟩
  let _ := hnE
  apply SimpleGraph.Connected.mk
  intro a b
  have hRoute := actual_origin_lifted_fan_side_routes S i hf (a,1) (b,1)
  have hReach (s t : ActualOriginLiftedFanCell S i)
      (h : Relation.ReflTransGen (ActualOriginLiftedFanStep S i) s t) : G.Reachable s.1 t.1 := by
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (hStep _ _ h)
  exact hReach _ _ hRoute

/-- The actual retained radial gluing leaves a physical quotient tree.
Each pair joins distinct cells, faithfully retaining each individual
physical directed side of the original quotient. -/
theorem actual_origin_reduced_quotient_is_tree
    (hn : 3 ≤ n)
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (hArea : let _ := S.discrete
             let _ := S.free
             (OrbitSurface.area Γ univ).toReal = 2 * Real.pi * ((n : ℝ) - 2))
    (h : ActualOriginGenericLabelledGeometry S) :
    let D := {s : Side // ActualOriginReducedSide S i s}
    let m := actualOriginReducedSideMate S i hf h
    (actualOriginReducedQuotientGraph S i hf h).IsTree ∧
      (∀ s : D, s.val.1 ≠ (m s).val.1) ∧
      Function.Injective (fun s : D => (s.val.1,(m s).val.1)) := by
  let _ : Finite Cell := actual_origin_quotient_fan_cells_finite S i
  exact paired_side_graph_tree _ _
    (actual_origin_reduced_side_mate_involutive S i hf h)
    (fun s he => actual_origin_quotient_side_mate_ne_self S i hf s.val (congrArg Subtype.val he))
    (actual_origin_reduced_quotient_graph_connected S i hn hf hArea h)
    (actual_origin_reduced_side_count S i hn hf hArea h)

end WP.V5.Brownian.BC
