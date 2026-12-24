import Papers.WP.Proof.Topology.Annulus.CircleHomeomorphDegree
import Mathlib.Topology.Order.IntermediateValue

/-! The actual circle homeomorphism lifts to the real line and interpolates
with the linear map of the same signed period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped Topology unitInterval

namespace WP.Topology.SimpleLoopPrimitive

private def π : ℝ → UnitAddCircle := (↑)

private theorem pi_add_int (x : ℝ) (n : ℤ) : π (x + n) = π x := by
  have hn : ((n : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    ⟨n,by simp [zsmul_eq_mul]⟩
  change ((x + n : ℝ) : UnitAddCircle) = (x : UnitAddCircle)
  rw [AddCircle.coe_add,hn,add_zero]

private theorem int_of_pi_eq {x y : ℝ} (h : π x = π y) : ∃ n : ℤ, x = y + n := by
  have hy : ((x-y : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub,show (x : UnitAddCircle) = (y : UnitAddCircle) from h,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hy
  exact ⟨n,by
    have hR : (n : ℝ) = x-y := by simpa only [zsmul_eq_mul,mul_one] using hn
    linarith⟩

/-- A genuine real lift of a circle homeomorphism is injective and
translates by the corresponding signed full period. -/
theorem circle_homeomorph_global_real_lift (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    ∃ U : C(ℝ,ℝ), Injective U ∧ (∀ x, (U x : UnitAddCircle) = h (x : UnitAddCircle)) ∧
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ x, U (x+1) = U x + s := by
  obtain ⟨u,hu,hEnds⟩ := circle_homeomorph_real_lift_degree h
  let p : C(ℝ,UnitAddCircle) := ⟨π,AddCircle.continuous_mk' (1 : ℝ)⟩
  let H : C(UnitAddCircle,UnitAddCircle) := ⟨h,h.continuous⟩
  let J : C(UnitAddCircle,UnitAddCircle) := ⟨h.symm,h.symm.continuous⟩
  let cov := unitCover.isCoveringMap
  obtain ⟨U,⟨hU0,hU⟩,_⟩ := cov.existsUnique_continuousMap_lifts (H.comp p) 0 (u 0) (hu 0)
  have hProj (x : ℝ) : π (U x) = h (π x) := congrFun hU x
  have hRev : π 0 = (J.comp p) (u 0) := by
    change π 0 = h.symm (π (u 0))
    rw [show π (u 0) = h (π 0) from hu 0,h.symm_apply_apply]
  obtain ⟨V,⟨hV0,hV⟩,_⟩ := cov.existsUnique_continuousMap_lifts (J.comp p) (u 0) 0 hRev
  have hVProj (x : ℝ) : π (V x) = h.symm (π x) := congrFun hV x
  have hVI : π ∘ (V ∘ U) = π ∘ id := by
    funext x
    change π (V (U x)) = π x
    rw [hVProj,hProj,h.symm_apply_apply]
  have hVU := cov.eq_of_comp_eq (V.continuous.comp U.continuous) continuous_id hVI 0
    (by change V (U 0) = 0; rw [hU0,hV0])
  let inc : C(unitInterval,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  have hQ : π ∘ (U.comp inc) = π ∘ u := by
    funext x
    exact (hProj (x : ℝ)).trans (hu x).symm
  have hEq := cov.eq_of_comp_eq (U.comp inc).continuous u.continuous hQ (0 : unitInterval) hU0
  have hU1 : U 1 = u 1 := congrFun hEq 1
  have hS : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ U 1 = U 0 + s := by
    rcases hEnds with h | h
    · exact ⟨1,Or.inl rfl,by rw [hU0,hU1,h]; norm_num⟩
    · exact ⟨-1,Or.inr rfl,by rw [hU0,hU1,h]; push_cast; ring⟩
  obtain ⟨s,hs,h1⟩ := hS
  have hN : π ∘ (fun x : ℝ => U (x+1)) = π ∘ (fun x : ℝ => U x+s) := by
    funext x
    change π (U (x+1)) = π (U x+s)
    rw [pi_add_int,hProj,hProj,show π (x+1) = π x by simpa using pi_add_int x 1]
  have hShift := cov.eq_of_comp_eq (U.continuous.comp (continuous_id.add continuous_const))
    (U.continuous.add continuous_const) hN 0 (by
      change U (0+1) = U 0+s
      simpa only [zero_add] using h1)
  exact ⟨U,Function.LeftInverse.injective (congrFun hVU),hProj,s,hs,congrFun hShift⟩

private theorem lift_shift_int (U : C(ℝ,ℝ)) (s : ℤ) (hShift : ∀ x, U (x+1) = U x+s)
    (n : ℤ) (x : ℝ) : U (x+n) = U x + (n : ℝ) * s := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show x + ((n : ℝ) + 1) = (x + n) + 1 by ring,hShift,ih]
    ring
  | pred n ih =>
    push_cast at ih ⊢
    have h := hShift (x + (-(n : ℝ) - 1))
    rw [show x + (-(n : ℝ) - 1) + 1 = x + -(n : ℝ) by ring,ih] at h
    linarith

/-- An actual family of circle homeomorphisms between the given map and
the linear circle map with its signed degree. -/
theorem circle_homeomorph_isotopy_id_or_reflection (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    ∃ (s : ℤ) (H : C(unitInterval × UnitAddCircle,UnitAddCircle)),
      (s = 1 ∨ s = -1) ∧ (∀ t, Bijective (fun z => H (t,z))) ∧
      (∀ z, H (0,z) = h z) ∧ (∀ z, H (1,z) = s • z) := by
  obtain ⟨U,hU,hP,s,hs,hShift⟩ := circle_homeomorph_global_real_lift h
  have hSq : (s : ℝ)*(s : ℝ) = 1 := by rcases hs with h | h <;> simp [h]
  let v (x : ℝ) := (s : ℝ) * U x
  have hvCont : Continuous v := continuous_const.mul U.continuous
  have hvInj : Injective v := fun x y hxy => hU (mul_left_cancel₀ (by
    intro h; simp [h] at hSq : (s : ℝ) ≠ 0) hxy)
  have hvN (x : ℝ) (n : ℤ) : v (x+n) = v x+n := by
    unfold v
    rw [lift_shift_int U s hShift]
    linear_combination (n : ℝ) * hSq
  have hv : StrictMono v := by
    rcases hvCont.strictMono_of_inj hvInj with hm | hm
    · exact hm
    · have h := hm (show (0 : ℝ) < 1 by norm_num)
      rw [show (1 : ℝ) = 0 + ((1 : ℤ) : ℝ) by norm_num,hvN] at h
      norm_num at h
  let f (t : unitInterval) (x : ℝ) := (1-t.val) * v x + t.val * x
  have hf : Continuous (fun p : unitInterval × ℝ => f p.1 p.2) := by
    unfold f
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (hvCont.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)
  have hfN (t : unitInterval) (x : ℝ) (n : ℤ) : f t (x+n) = f t x+n := by
    unfold f
    rw [hvN]
    ring
  have hfMono (t : unitInterval) : StrictMono (f t) := by
    intro x y hxy
    have hy := hv hxy
    change (1-t.val) * v x + t.val*x < (1-t.val) * v y + t.val*y
    rcases eq_or_lt_of_le t.property.1 with he | ht
    · rw [← he]
      simpa only [sub_zero,one_mul,zero_mul,add_zero]
    · exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left hy.le (sub_nonneg.mpr t.property.2))
        (mul_lt_mul_of_pos_left hxy ht)
  let r (z : UnitAddCircle) := (QuotientAddGroup.mk_surjective z).choose
  have hr (z : UnitAddCircle) : π (r z) = z := (QuotientAddGroup.mk_surjective z).choose_spec
  let F (p : unitInterval × UnitAddCircle) := π (f p.1 (r p.2))
  have hF (t : unitInterval) (x : ℝ) : F (t,π x) = π (f t x) := by
    obtain ⟨n,hn⟩ := int_of_pi_eq (hr (π x))
    change π (f t (r (π x))) = _
    rw [hn,hfN,pi_add_int]
  have hOpen : IsOpenQuotientMap π := ⟨QuotientAddGroup.mk_surjective,
    AddCircle.continuous_mk' (1 : ℝ),unitCover.isCoveringMap.isOpenMap⟩
  have hCont : Continuous F := by
    rw [← (IsOpenQuotientMap.id.prodMap hOpen).continuous_comp_iff]
    have hEq : F ∘ Prod.map (id : unitInterval → unitInterval) π =
        fun p : unitInterval × ℝ => π (f p.1 p.2) := by funext p; exact hF p.1 p.2
    rw [hEq]
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp hf
  have hBij (t : unitInterval) : Bijective (fun z => F (t,z)) := by
    constructor
    · intro a b he
      have hab : π (f t (r a)) = π (f t (r b)) := he
      obtain ⟨n,hn⟩ := int_of_pi_eq hab
      have hc : f t (r a) = f t (r b+n) := hn.trans (hfN t (r b) n).symm
      have h := congrArg π ((hfMono t).injective hc)
      rwa [pi_add_int,hr,hr] at h
    · intro z
      have he : f t 1 = f t 0+1 := by simpa using hfN t 0 1
      obtain ⟨y,hy,hyz⟩ : z ∈ ((↑) : ℝ → UnitAddCircle) '' Ico (f t 0) (f t 0+1) := by
        rw [AddCircle.coe_image_Ico_eq]
        exact mem_univ z
      have hY : y ∈ Icc (f t 0) (f t 1) := ⟨hy.1,hy.2.le.trans_eq he.symm⟩
      have hft : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
      obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hft.continuousOn hY
      exact ⟨π x,(hF t x).trans ((congrArg π hx).trans hyz)⟩
  let Z : C(unitInterval × UnitAddCircle,UnitAddCircle) :=
    ⟨fun p => s • F p,continuous_const.smul hCont⟩
  have hsInv : Function.Involutive (fun z : UnitAddCircle => s • z) := by
    rcases hs with h | h <;> intro z <;> simp [h]
  refine ⟨s,Z,hs,fun t => hsInv.bijective.comp (hBij t),?_,?_⟩
  · intro z
    change s • F (0,z) = h z
    rw [←hr z,hF]
    change s • π ((1-0) * v (r z) + 0 * r z) = h (π (r z))
    simp only [sub_zero,one_mul,zero_mul,add_zero,v]
    rw [show h (π (r z)) = π (U (r z)) from (hP _).symm]
    rcases hs with h | h <;> simp [h,π,AddCircle.coe_neg]
  · intro z
    change s • F (1,z) = s • z
    rw [←hr z,hF]
    change s • π ((1-1) * v (r z) + 1 * r z) = s • π (r z)
    simp only [sub_self,zero_mul,one_mul,zero_add]

end WP.Topology.SimpleLoopPrimitive
