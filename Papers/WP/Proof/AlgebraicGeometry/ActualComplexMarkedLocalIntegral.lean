import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedSheetIntegral

/-! The local transfer identity between the two supports and its finite additivity. -/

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

open MeasureTheory
variable (R : P.Pairs) (u v : Cutoff P) {F G : RealModel d → ℝ}
    {S T : Set (RealModel d)}

structure Transferred (F G : RealModel d → ℝ) (S : Set (RealModel d)) : Prop where
  source : IntegrableOn (fun z => u.realWeight z * G z) S
  target : Integrable (fun w => back R u v.target S w * F w)
  integral : (∫ z in S, u.realWeight z * G z) = ∫ w, back R u v.target S w * F w

theorem transfer_empty : Transferred R u v F G ∅ := by
  constructor <;> simp [back]

theorem Transferred.union (hS : Transferred R u v F G S) (hT : Transferred R u v F G T)
    (hd : Disjoint S T) (hm : MeasurableSet T) (hs : Function.support F ⊆ v.realSupport) :
    Transferred R u v F G (S ∪ T) := by
  have h (w) : back R u v.target (S ∪ T) w * F w =
      back R u v.target S w * F w + back R u v.target T w * F w := by
    by_cases hw : F w = 0
    · simp [hw]
    let _ := incoming_finite R u v.target (v.inside (hs hw))
    let _ := Fintype.ofFinite (incoming R u v.target (complexify d w))
    simp only [back,finsum_eq_sum_of_fintype,Set.indicator_union_of_disjoint hd,
      Finset.sum_add_distrib,add_mul]
  constructor
  · exact hS.source.union hT.source
  · simp_rw [h]
    exact hS.target.add hT.target
  · simp_rw [h]
    rw [integral_add hS.target hT.target,setIntegral_union hd hm hS.source hT.source,
      hS.integral,hT.integral]

set_option maxHeartbeats 1000000 in
-- The finite cover on the source provides each summand of the reverse sum exactly once.
theorem local_transfer {x : Model d} (hx : x ∈ (P u.target).coordinates.domain)
    (hS : S ⊆ u.realSupport) (hM : MeasurableSet S)
    (hG : ∀ z ∈ S, GoodAt R u.target v hx z)
    (hF : Integrable F) (hs : Function.support F ⊆ v.realSupport)
    (he : ∀ z ∈ S, G z = ∑ᶠ a, pullValue R u v hx a F z) :
    Transferred R u v F G S := by
  classical
  let J := Branches R u.target v x
  let _ := fibre_finite R hx v.compact v.inside
  let _ := Fintype.ofFinite J
  let L (a : J) (z) := u.realWeight z * pullValue R u v hx a F z
  let H (a : J) (w) := imageWeight R u v hx S a w * F w
  have hl (a : J) (_ : a ∈ Finset.univ) : IntegrableOn (L a) S :=
    (sheet_integral R u v hx hS hG hM a F hF).1
  have hr (a : J) (_ : a ∈ Finset.univ) : Integrable (H a) :=
    (sheet_integral R u v hx hS hG hM a F hF).2.1
  have he' : (fun z => u.realWeight z * G z) =ᵐ[volume.restrict S]
      fun z => ∑ a : J, L a z := by
    filter_upwards [ae_restrict_mem hM] with z hz
    rw [he z hz,finsum_eq_sum_of_fintype,Finset.mul_sum]
  have ho : (fun w => back R u v.target S w * F w) = fun w => ∑ a : J, H a w := by
    funext w
    unfold H
    rw [← Finset.sum_mul]
    by_cases hw : F w = 0
    · rw [hw,mul_zero,mul_zero]
    rw [← local_reverse R u v hx hS hG w (hs hw),finsum_eq_sum_of_fintype]
  constructor
  · exact (integrable_finsetSum _ hl).congr he'.symm
  · rw [ho]
    exact integrable_finsetSum _ hr
  · rw [ho, integral_congr_ae he', integral_finsetSum _ hl, integral_finsetSum _ hr]
    exact Finset.sum_congr rfl fun a _ => (sheet_integral R u v hx hS hG hM a F hF).2.2

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
