import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedReverseSheets

/-! Counting the reversed sheets by the images of any measurable part of a source chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable (R : P.Pairs) (u v : Cutoff P) {x : Model d}
    (hx : x ∈ (P u.target).coordinates.domain)
    {S : Set (RealModel d)} (hS : S ⊆ u.realSupport)
    (hG : ∀ z ∈ S, GoodAt R u.target v hx z)

local notation "J" => Branches R u.target v x
local notation "L" => sheetMove R u.target v hx
local notation "B" => branchValue R u.target v hx
local notation "e" => complexify d

def imageWeight (S : Set (RealModel d)) (a : J) (w : RealModel d) : ℝ :=
  (L a '' S).indicator (u.realWeight ∘ (L a).symm) w

theorem sheet_coord (a : J) (z : RealModel d) : e (L a z) = (B a (e z)).1 :=
  (complexify d).apply_symm_apply _

set_option maxHeartbeats 1650000 in
-- The index records the value on the actual comparison scheme even at a fixed point.
include hG hS in
theorem local_reverse (w : RealModel d) (hw : w ∈ v.realSupport) :
    (∑ᶠ a : J, imageWeight R u v hx S a w) = back R u v.target S w := by
  classical
  let _ := fibre_finite R hx v.compact v.inside
  let _ := incoming_finite R u v.target (v.inside hw)
  let _ := Fintype.ofFinite J
  let _ := Fintype.ofFinite (incoming R u v.target (e w))
  let z (a : J) := (L a).symm w
  let pos (a : J) := imageWeight R u v hx S a w ≠ 0
  have invp (a : J) (h : pos a) : z a ∈ S ∧ L a (z a) = w := by
    have hm : w ∈ L a '' S := Set.mem_of_indicator_ne_zero h
    obtain ⟨r,hr,he⟩ := hm
    have he' : z a = r := by
      rw [show z a = (L a).symm w from rfl,← he,(L a).left_inv ((hG r hr).1 a)]
    rwa [he', and_iff_right hr]
  have val (a : J) (h : pos a) : (B a (e (z a))).1 = e w :=
    (sheet_coord R u v hx a _).symm.trans (congrArg e (invp a h).2)
  let k (a : J) (h : pos a) : incoming R u v.target (e w) := by
    have ha := (invp a h).1
    have hz := (hG _ ha).1 a
    rw [sheetMove, Arrow.homeo_source] at hz
    let H := (branchArrow R u.target v hx a).branch
    refine ⟨(e (z a), (B a (e (z a))).2), hS ha, H.left _ hz, ?_⟩
    rw [← val a h]
    exact H.right _ hz
  rw [back,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  refine Finset.sum_bij_ne_zero (fun a _ h => k a h) (fun _ _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · intro a _ ha b _ hb he
    have hez : z a = z b := (complexify d).injective (congrArg (fun r => r.val.1) he)
    have hep : (B a (e (z a))).2 = (B b (e (z b))).2 := congrArg (fun r => r.val.2) he
    rw [hez] at hep
    apply (hG _ (invp b hb).1).2.1
    apply Prod.ext _ hep
    rw [← hez, val a ha, hez, val b hb]
  · intro r _ hr
    let q := (complexify d).symm r.val.1
    have hq : q ∈ S := Set.mem_of_indicator_ne_zero hr
    have eq : e q = r.val.1 := (complexify d).apply_symm_apply _
    have hl : (e w,r.val.2) ∈ Fibre R u.target v.target (e q) v.support :=
      ⟨hw,by rw [eq];exact r.property.2.1,r.property.2.2⟩
    obtain ⟨a,ha⟩ := (hG q hq).2.2.1 _ hl
    have hs : L a q = w := (complexify d).injective
      ((sheet_coord R u v hx a q).trans (congrArg Prod.fst ha.symm))
    have he : z a = q := by
      rw [show z a = (L a).symm w from rfl,← hs,(L a).left_inv ((hG q hq).1 a)]
    have hp : pos a := by
      change imageWeight R u v hx S a w ≠ 0
      rw [imageWeight,Set.indicator_of_mem (show w ∈ L a '' S from ⟨q,hq,hs⟩)]
      change u.realWeight (z a) ≠ 0
      rw [he]
      exact fun e' => hr (by rw [Set.indicator_of_mem hq];exact e')
    refine ⟨a,Finset.mem_univ _,hp,Subtype.ext ?_⟩
    change (e (z a), (B a (e (z a))).2) = r.val
    rw [he,← ha,eq]
  · intro a _ h
    rw [imageWeight, Set.indicator_of_mem (show w ∈ L a '' S from ⟨_,invp a h⟩)]
    change _ = S.indicator u.realWeight ((complexify d).symm (e (z a)))
    rw [ContinuousLinearEquiv.symm_apply_apply, Set.indicator_of_mem (invp a h).1]
    rfl

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
