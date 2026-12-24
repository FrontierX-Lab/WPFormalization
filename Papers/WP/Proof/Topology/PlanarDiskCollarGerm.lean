import Papers.WP.Proof.Topology.Annulus.CircleHomeomorphIsotopy
import Papers.WP.Proof.Topology.PlanarClosedAnnulus
import Papers.WP.Proof.Topology.PlanarRelativeJordanChange

/-! Prescribe the original boundary map of a genuine closed disk while
making its central germ the identity or the chosen linear reflection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Function Complex
open scoped ComplexConjugate unitInterval Topology

namespace WP.Topology.PlanarDiskCollarGerm

open SimpleLoopPrimitive (circle_homeomorph_isotopy_id_or_reflection)

private abbrev Disk := closedBall (0 : ℂ) 1
private abbrev Sphere := sphere (0 : ℂ) 1
def sphereInDisk (z : Sphere) : Disk := ⟨z.val,sphere_subset_closedBall z.property⟩
private def C : UnitAddCircle ≃ₜ Sphere := AddCircle.homeomorphCircle one_ne_zero

/-- The disk germ used for the negative circle degree. -/
def reflectedAtPhase (a : ℝ) : ℂ ≃ₜ ℂ := by
  let u := AddCircle.toCircle (a : UnitAddCircle)
  let f (z : ℂ) := (u : ℂ) * conj z
  have hInv (z : ℂ) : f (f z) = z := by
    dsimp only [f]
    rw [map_mul,starRingEnd_self_apply,← Circle.coe_inv_eq_conj,← mul_assoc,
      ← Circle.coe_mul,mul_inv_cancel,Circle.coe_one,one_mul]
  have hCont : Continuous f := continuous_const.mul Complex.continuous_conj
  exact ⟨⟨f,f,hInv,hInv⟩,hCont,hCont⟩

def signMap (s : ℤ) (a : ℝ) : ℂ ≃ₜ ℂ :=
  if s = 1 then Homeomorph.refl ℂ else reflectedAtPhase a

theorem signMap_norm (s : ℤ) (a : ℝ) (z : ℂ) : ‖signMap s a z‖ = ‖z‖ := by
  by_cases h : s = 1
  · simp [signMap,h]
  · change ‖(if s = 1 then Homeomorph.refl ℂ else reflectedAtPhase a) z‖ = ‖z‖
    rw [if_neg h]
    change ‖(AddCircle.toCircle (a : UnitAddCircle) : ℂ) * conj z‖ = ‖z‖
    rw [norm_mul,Circle.norm_coe,Complex.norm_conj,one_mul]

theorem signMap_smul (s : ℤ) (a r : ℝ) (z : ℂ) :
    signMap s a (r • z) = r • signMap s a z := by
  by_cases h : s = 1
  · simp [signMap,h]
  · have he : signMap s a = reflectedAtPhase a := ite_eq_right h
    rw [he]
    change (AddCircle.toCircle (a : UnitAddCircle) : ℂ) * conj (r • z) =
      r • ((AddCircle.toCircle (a : UnitAddCircle) : ℂ) * conj z)
    rw [Algebra.smul_def,Algebra.smul_def,map_mul]
    change (AddCircle.toCircle (a : UnitAddCircle) : ℂ) * (conj (r : ℂ) * conj z) =
      (r : ℂ) * ((AddCircle.toCircle (a : UnitAddCircle) : ℂ) * conj z)
    rw [Complex.conj_ofReal]
    ring

private def signedPhase (s : ℤ) (a : ℝ) : ℝ := if s = 1 then 0 else a

private theorem signMap_circle (s : ℤ) (hs : s = 1 ∨ s = -1) (a : ℝ) (z : Sphere) :
    (C (((signedPhase s a : ℝ) : UnitAddCircle) + s • C.symm z)).val = signMap s a z.val := by
  have hz : AddCircle.toCircle (C.symm z) = z := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact C.apply_symm_apply z
  rcases hs with hs | hs
  · subst s
    simp [signedPhase,signMap,C.apply_symm_apply]
  · subst s
    have hm : ¬(-1 : ℤ) = 1 := by norm_num
    have hC (v : UnitAddCircle) : C v = AddCircle.toCircle v := AddCircle.homeomorphCircle_apply one_ne_zero v
    rw [hC]
    simp only [signedPhase,hm,if_false,neg_one_zsmul,AddCircle.toCircle_add,AddCircle.toCircle_neg,hz,
      Circle.coe_mul,Circle.coe_inv_eq_conj,signMap]
    change (AddCircle.toCircle (a : UnitAddCircle) : ℂ) * conj z.val = _
    rfl

private def Inner : Set Disk := {z | ‖z.val‖ ≤ 1/2}
private def Annulus : Set Disk := {z | 1/2 ≤ ‖z.val‖}

private def polar : Sphere × unitInterval ≃ₜ Annulus :=
  (PlanarClosedAnnulus.closedAnnulus (1/2) 1 (by norm_num) (by norm_num)).trans
    { toFun := fun z => ⟨⟨z.val,by simpa only [mem_closedBall,dist_zero_right] using z.property.2⟩,z.property.1⟩
      invFun := fun z => ⟨z.val.val,z.property,by simpa only [mem_closedBall,dist_zero_right] using z.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk (fun z =>
        mem_closedBall.mpr (by simpa only [dist_zero_right] using z.property.2))).subtype_mk
          (fun z => z.property.1)
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        (fun z => by
          change (1/2 : ℝ) ≤ ‖z.val.val‖ ∧ ‖z.val.val‖ ≤ 1
          exact ⟨z.property,by simpa only [mem_closedBall,dist_zero_right] using z.val.property⟩) }

private theorem polar_coe (z : Sphere) (t : unitInterval) :
    (polar (z,t)).val.val =
      (PlanarClosedAnnulus.closedAnnulus (1/2) 1 (by norm_num) (by norm_num) (z,t)).val := rfl

private theorem polar_radius (z : Sphere) (t : unitInterval) :
    ‖(polar (z,t)).val.val‖ = (1/2 : ℝ)*t.val + 1/2 := by
  rw [polar_coe,PlanarClosedAnnulus.closedAnnulus_coe,norm_smul,
    Real.norm_of_nonneg (by linarith [t.property.1]),mem_sphere_zero_iff_norm.mp z.property,mul_one]
  ring

private def innerSign (s : ℤ) (a : ℝ) : Inner ≃ₜ Inner := by
  let e : Disk ≃ₜ Disk := (signMap s a).subtype (fun z => by
    simp only [mem_closedBall,dist_zero_right,signMap_norm])
  exact e.subtype (fun z => by
    change ‖z.val‖ ≤ (1/2 : ℝ) ↔ ‖signMap s a z.val‖ ≤ 1/2
    rw [signMap_norm])

private theorem innerSign_coe (s : ℤ) (a : ℝ) (z : Inner) :
    (innerSign s a z).val.val = signMap s a z.val.val := rfl

private theorem innerSign_norm (s : ℤ) (a : ℝ) (z : Inner) :
    ‖(innerSign s a z).val.val‖ = ‖z.val.val‖ := signMap_norm s a _

/-- Extend a given original circle map into the same closed disk. On its
central half disk the extension is either identity or the specified real
reflection. The two alternatives are decided by the actual circle degree. -/
theorem disk_homeomorph_with_prescribed_linear_germ (a : ℝ) (θ : Sphere ≃ₜ Sphere) :
    ∃ (s : ℤ) (H : Disk ≃ₜ Disk), (s = 1 ∨ s = -1) ∧
      (∀ z : Sphere, H (sphereInDisk z) = sphereInDisk (θ z)) ∧
      ∀ z : Inner, (H z.val).val = signMap s a z.val.val := by
  let θ₀ := C.trans (θ.trans C.symm)
  obtain ⟨s,U,hs,hBij,hU0,hU1⟩ := circle_homeomorph_isotopy_id_or_reflection θ₀
  let u (t : unitInterval) := unitInterval.symm t
  let a₀ (t : unitInterval) : UnitAddCircle := ((signedPhase s a * (u t).val : ℝ) : UnitAddCircle)
  let k (p : Sphere × unitInterval) : Sphere := C (a₀ p.2 + U (u p.2,C.symm p.1))
  have hu : Continuous u := unitInterval.continuous_symm
  have ha : Continuous a₀ :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_const.mul (continuous_subtype_val.comp hu))
  have hk : Continuous k := C.continuous.comp
    ((ha.comp continuous_snd).add (U.continuous.comp
      ((hu.comp continuous_snd).prodMk (C.symm.continuous.comp continuous_fst))))
  let f (p : Sphere × unitInterval) := (k p,p.2)
  have hf : Bijective f := by
    have hAng (t : unitInterval) : Bijective (fun z : Sphere => k (z,t)) :=
      C.bijective.comp ((Equiv.addLeft (a₀ t)).bijective.comp
        ((hBij (u t)).comp C.symm.bijective))
    constructor
    · rintro ⟨z,t⟩ ⟨w,r⟩ he
      have hr : t = r := congrArg Prod.snd he
      subst r
      exact Prod.ext ((hAng t).injective (congrArg Prod.fst he)) rfl
    · rintro ⟨z,t⟩
      obtain ⟨w,hw⟩ := (hAng t).surjective z
      exact ⟨(w,t),Prod.ext hw rfl⟩
  let ψ := (hk.prodMk continuous_snd).homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
  let E := polar.symm.trans (ψ.trans polar)
  have hENorm (z : Annulus) : ‖(E z).val.val‖ = ‖z.val.val‖ := by
    obtain ⟨p,rfl⟩ := polar.surjective z
    change ‖(polar (ψ (polar.symm (polar p)))).val.val‖ = _
    rw [polar.symm_apply_apply]
    exact (polar_radius (k p) p.2).trans (polar_radius p.1 p.2).symm
  have hE0 (w : Sphere) : (E (polar (w,0))).val.val = signMap s a (polar (w,0)).val.val := by
    change (polar (ψ (polar.symm (polar (w,0))))).val.val = _
    rw [polar.symm_apply_apply]
    have hk₀ : (k (w,0)).val = signMap s a w.val := by
      change (C (a₀ 0 + U (u 0,C.symm w))).val = _
      have hu0 : u 0 = 1 := unitInterval.symm_zero
      rw [hu0,hU1]
      simpa only [a₀,hu0,show ((1 : unitInterval) : ℝ) = 1 from rfl,mul_one] using
        signMap_circle s hs a w
    change (polar (k (w,0),0)).val.val = signMap s a (polar (w,0)).val.val
    rw [polar_coe,polar_coe,PlanarClosedAnnulus.closedAnnulus_zero,
      PlanarClosedAnnulus.closedAnnulus_zero,signMap_smul,hk₀]
  have hE1 (w : Sphere) : (E (polar (w,1))).val.val = (θ w).val := by
    change (polar (ψ (polar.symm (polar (w,1))))).val.val = _
    rw [polar.symm_apply_apply]
    have hk₁ : k (w,1) = θ w := by
      change C (a₀ 1 + U (u 1,C.symm w)) = _
      have hu1 : u 1 = 0 := unitInterval.symm_one
      rw [hu1,hU0]
      simp [a₀,hu1,θ₀,C.apply_symm_apply,C.symm_apply_apply]
    change (polar (k (w,1),1)).val.val = _
    rw [polar_coe,PlanarClosedAnnulus.closedAnnulus_one,hk₁,one_smul]
  let T (i : Bool) : Set Disk := if i then Annulus else Inner
  let v : (i : Bool) → T i ≃ₜ T i
    | false => innerSign s a
    | true => E
  have hClosed (i : Bool) : IsClosed (T i) := by
    cases i
    · exact isClosed_le continuous_subtype_val.norm continuous_const
    · exact isClosed_le continuous_const continuous_subtype_val.norm
  have hCover : (⋃ i, T i) = univ := by
    apply eq_univ_of_forall
    intro z
    rcases le_total ‖z.val‖ (1/2 : ℝ) with h | h
    · exact mem_iUnion.mpr ⟨false,h⟩
    · exact mem_iUnion.mpr ⟨true,h⟩
  have hNorm (i : Bool) (z : T i) : ‖(v i z).val.val‖ = ‖z.val.val‖ := by
    cases i
    · exact innerSign_norm s a z
    · exact hENorm z
  have hAgree (z : Disk) (hz : z ∈ Inner) (hz' : z ∈ Annulus) :
      (innerSign s a ⟨z,hz⟩).val = (E ⟨z,hz'⟩).val := by
    obtain ⟨⟨w,t⟩,he⟩ := polar.surjective ⟨z,hz'⟩
    have hRad := polar_radius w t
    rw [he] at hRad
    have ht : t = 0 := Subtype.ext (by
      change t.val = 0
      change ‖z.val‖ ≤ (1/2:ℝ) at hz
      change ‖z.val‖ = (1/2 : ℝ) * t.val + 1/2 at hRad
      linarith [t.property.1])
    subst t
    apply Subtype.ext
    rw [innerSign_coe,← he,hE0]
    exact congrArg (signMap s a) (congrArg (fun q : Annulus => q.val.val) he).symm
  have hFor (i j : Bool) (z : Disk) (hi : z ∈ T i) (hj : z ∈ T j) :
      (v i ⟨z,hi⟩).val = (v j ⟨z,hj⟩).val := by
    cases i <;> cases j
    · rfl
    · exact hAgree z hi hj
    · exact (hAgree z hj hi).symm
    · rfl
  have hMem (i j : Bool) (z : T i) : (v i z).val ∈ T j ↔ z.val ∈ T j := by
    cases j
    · change ‖(v i z).val.val‖ ≤ (1/2:ℝ) ↔ _
      rw [hNorm]
      rfl
    · change (1/2:ℝ) ≤ ‖(v i z).val.val‖ ↔ _
      rw [hNorm]
      rfl
  have hRev (i j : Bool) (z : Disk) (hi : z ∈ T i) (hj : z ∈ T j) :
      ((v i).symm ⟨z,hi⟩).val = ((v j).symm ⟨z,hj⟩).val := by
    let y := (v i).symm ⟨z,hi⟩
    have he : v i y = ⟨z,hi⟩ := (v i).apply_symm_apply _
    have hy : y.val ∈ T j := (hMem i j y).mp (by rw [he]; exact hj)
    have hyj : v j ⟨y.val,hy⟩ = ⟨z,hj⟩ :=
      Subtype.ext ((hFor i j y.val y.property hy).symm.trans (congrArg Subtype.val he))
    exact (congrArg Subtype.val ((v j).apply_eq_iff_eq_symm_apply.mp hyj))
  obtain ⟨H,hH⟩ := PlanarRelativeJordanChange.glue_closed_homeomorphs T T hClosed hClosed
    hCover hCover v hFor hRev
  refine ⟨s,H,hs,?_,fun z => ?_⟩
  · intro w
    have he : (polar (w,1)).val = sphereInDisk w := Subtype.ext (by
      change (polar (w,1)).val.val = w.val
      rw [polar_coe,PlanarClosedAnnulus.closedAnnulus_one,one_smul])
    rw [← he,hH true (polar (w,1))]
    exact Subtype.ext (hE1 w)
  · exact congrArg Subtype.val (hH false z)

end WP.Topology.PlanarDiskCollarGerm
