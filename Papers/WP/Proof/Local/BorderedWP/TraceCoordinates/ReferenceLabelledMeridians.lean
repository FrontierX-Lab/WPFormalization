import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.CuspMeridianMonodromy
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceMeridianCover

/-! Identify the two fixed finite-puncture meridians with two of the
given labelled primitive parabolics in the actual reference deck. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Spectral.Classical WP.V5.Spectral.MarkedTopologyProof
open WP.V5.Stage1.CorePI1 WP.Geometry.HyperbolicCusps

private def oppositeInv (G : Type*) [Group G] : Gᵐᵒᵖ ≃* G where
  toFun a := a.unop⁻¹
  invFun a := MulOpposite.op a⁻¹
  left_inv a := by simp
  right_inv a := by simp
  map_mul' a b := by simp only [MulOpposite.unop_mul,mul_inv_rev]

section Lifted

open WP.Geometry.HyperbolicModel in
private def modelDeckEquiv (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (z : ℍ) (e : OrbitSurface Γ ≃ₜ PantsInterior) (x : PantsInterior)
    (hx : e (OrbitSurface.projection Γ z) = x) : FundamentalGroup PantsInterior x ≃* Γ := by
  subst x
  let f := MulEquiv.ofBijective
    (FundamentalGroup.map (⟨e,e.continuous⟩ : C(OrbitSurface Γ,PantsInterior)) (OrbitSurface.projection Γ z))
    (pi1_map_homeomorph_bijective e (OrbitSurface.projection Γ z))
  exact f.symm.trans ((Loops.fundamentalGroupEquiv Γ z).trans (oppositeInv Γ))

open WP.Geometry.HyperbolicModel in
private theorem model_cusp_monodromy_zpow (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (z : ℍ) (e : OrbitSurface Γ ≃ₜ PantsInterior)
    (c : ParabolicCuspClass Γ) (x : PantsInterior) (hx : e (OrbitSurface.projection Γ z) = x)
    {y : PantsInterior} (α : Path x y) (γ : Path y y)
    (hc : ∀ t, γ t ∈ e '' originalSmallCusp Γ c) :
    ∃ (b : Γ) (n : ℤ),
      modelDeckEquiv Γ z e x hx (FundamentalGroup.fromPath ⟦α.trans (γ.trans α.symm)⟧) =
        b * (cuspClassPrimitive Γ c).val ^ n * b⁻¹ := by
  subst x
  let p : Path (OrbitSurface.projection Γ z) (e.symm y) :=
    (α.map e.symm.continuous).cast (e.symm_apply_apply _).symm rfl
  let g := γ.map e.symm.continuous
  have hg (t : unitInterval) : g t ∈ originalSmallCusp Γ c := by
    obtain ⟨u,hu,he⟩ := hc t
    change e.symm (γ t) ∈ _
    rw [← he,e.symm_apply_apply]
    exact hu
  obtain ⟨b,n,hn⟩ := original_cusp_loop_monodromy Γ c
    (⟨z,rfl⟩ : OrbitSurface.projection Γ ⁻¹' {OrbitSurface.projection Γ z}) p g hg
  have hmap : FundamentalGroup.map (⟨e,e.continuous⟩ : C(OrbitSurface Γ,PantsInterior))
      (OrbitSurface.projection Γ z) (FundamentalGroup.fromPath ⟦p.trans (g.trans p.symm)⟧) =
        FundamentalGroup.fromPath ⟦α.trans (γ.trans α.symm)⟧ := by
    change Path.Homotopic.Quotient.mk (((p.trans (g.trans p.symm)).map e.continuous)) = _
    congr 1
    apply Path.ext
    funext t
    change e ((p.trans (g.trans p.symm)) t) = _
    simp only [Path.trans_apply,Path.symm_apply]
    split_ifs <;> exact e.apply_symm_apply _
  refine ⟨b,-n,?_⟩
  rw [← hmap]
  let f := MulEquiv.ofBijective
    (FundamentalGroup.map (⟨e,e.continuous⟩ : C(OrbitSurface Γ,PantsInterior)) (OrbitSurface.projection Γ z))
    (pi1_map_homeomorph_bijective e (OrbitSurface.projection Γ z))
  let g₀ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans (g.trans p.symm)))
  change (modelDeckEquiv Γ z e (e (OrbitSurface.projection Γ z)) rfl) (f g₀) = _
  change (oppositeInv Γ) (Loops.fundamentalGroupEquiv Γ z (f.symm (f g₀))) = _
  rw [MulEquiv.symm_apply_apply]
  change (((Loops.projection_isQuotientCoveringMap Γ).fundamentalGroupToMulOpposite
      (⟨z,rfl⟩ : OrbitSurface.projection Γ ⁻¹' {OrbitSurface.projection Γ z})
      (FundamentalGroup.fromPath ⟦p.trans (g.trans p.symm)⟧)).unop)⁻¹ = _
  rw [hn,mul_inv_rev,mul_inv_rev,inv_inv,zpow_neg,mul_assoc]

end Lifted

private theorem close_model_meridian_in_label (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (z : ℍ)
    (e : WP.Geometry.HyperbolicModel.OrbitSurface l.group ≃ₜ PantsInterior)
    (hz : e (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z) = pantsInteriorBasepoint)
    (P : PeripheralSystem Γ 3) (i : Fin 3) (r : ℝ) (hr : 0 < r) (j : Fin 2)
    (hEnd : referenceModelEnd r (Fin.castLE (by norm_num : 2 ≤ 3) j) ⊆
      e '' originalSmallCusp l.group (labelledCusp Γ l P i)) :
    let E := (modelDeckEquiv l.group z e pantsInteriorBasepoint hz).trans l.equivalence
    let m := if j = 0 then pantsInteriorLeftMeridian else pantsInteriorRightMeridian
    ∃ (b : Deck Γ) (n : ℤ), E m = b * (P.generator i) ^ n * b⁻¹ := by
  let E₀ := modelDeckEquiv l.group z e pantsInteriorBasepoint hz
  let m := if j = 0 then pantsInteriorLeftMeridian else pantsInteriorRightMeridian
  obtain ⟨y,α,γ,hγ,hm⟩ := pantsInterior_meridian_in_small_end j r hr
  have hγ' (t : unitInterval) : γ t ∈
      e '' originalSmallCusp l.group (labelledCusp Γ l P i) := by
    apply hEnd
    have ht := hγ t
    fin_cases j
    · exact ht
    · exact ht
  let c := labelledCusp Γ l P i
  obtain ⟨b,n,hn⟩ := model_cusp_monodromy_zpow l.group z e c pantsInteriorBasepoint hz α γ hγ'
  have hSource : ∃ (n : ℤ), E₀ m = b * (cuspClassPrimitive l.group c).val ^ n * b⁻¹ := by
    rcases hm with he | he
    · refine ⟨n,?_⟩
      change E₀ (FundamentalGroup.fromPath ⟦α.trans (γ.trans α.symm)⟧) = _ at hn
      rwa [he] at hn
    · refine ⟨-n,?_⟩
      change E₀ (FundamentalGroup.fromPath ⟦α.trans (γ.trans α.symm)⟧) = _ at hn
      rw [he,map_inv] at hn
      simpa only [inv_inv,mul_inv_rev,zpow_neg,mul_assoc] using congrArg Inv.inv hn
  obtain ⟨n,hn⟩ := hSource
  have hRep :
      (Quotient.mk (parabolicCuspSetoid l.group) (labelledPrimitive Γ l P i) :
        ParabolicCuspClass l.group) =
      Quotient.mk (parabolicCuspSetoid l.group) (cuspClassPrimitive l.group c) :=
    (Quotient.out_eq c).symm
  obtain ⟨a,ha⟩ := (parabolicCuspClass_eq_iff l.group
    (labelledPrimitive Γ l P i) (cuspClassPrimitive l.group c)).mp hRep
  let u := l.equivalence.symm (P.generator i)
  have hTransport (k : ℤ)
      (hk : (cuspClassPrimitive l.group c).val = a * u ^ k * a⁻¹) :
      ∃ (b : Deck Γ) (n : ℤ),
        l.equivalence (E₀ m) = b * (P.generator i) ^ n * b⁻¹ := by
    refine ⟨l.equivalence (b * a), k*n,?_⟩
    have hPow : ((cuspClassPrimitive l.group c).val) ^ n =
        a * u ^ (k*n) * a⁻¹ := by
      rw [hk]
      change (MulAut.conj a (u ^ k)) ^ n = MulAut.conj a (u ^ (k*n))
      rw [← map_zpow,← zpow_mul]
    rw [hn,hPow]
    have hEq : b * (a * u ^ (k*n) * a⁻¹) * b⁻¹ =
        (b*a) * u ^ (k*n) * (b*a)⁻¹ := by group
    rw [hEq,map_mul,map_mul,map_inv,map_zpow]
    rw [show l.equivalence u = P.generator i from l.equivalence.apply_symm_apply _]
  change ∃ (b : Deck Γ) (n : ℤ), l.equivalence (E₀ m) =
    b * (P.generator i) ^ n * b⁻¹
  rcases ha with ha | ha
  · apply hTransport 1
    rw [zpow_one]
    exact ha
  · apply hTransport (-1)
    rw [zpow_neg_one]
    exact ha

private theorem reference_meridian_power_is_signed {G : Type*} [Group G]
    (E : FundamentalGroup PantsInterior pantsInteriorBasepoint ≃* G) (j : Fin 2)
    (d : G) (h : ∃ (b : G) (n : ℤ),
      E (if j = 0 then pantsInteriorLeftMeridian else pantsInteriorRightMeridian) =
        b * d ^ n * b⁻¹) :
    ∃ b : G,
      E (if j = 0 then pantsInteriorLeftMeridian else pantsInteriorRightMeridian) = b*d*b⁻¹ ∨
      E (if j = 0 then pantsInteriorLeftMeridian else pantsInteriorRightMeridian) = b*d⁻¹*b⁻¹ := by
  obtain ⟨b,n,hb⟩ := h
  let u := Multiplicative.ofAdd (1 : ℤ)
  obtain ⟨f,hfl,hfr⟩ := exists_pantsInterior_hom_on_meridians u u
  let g := f.comp E.symm.toMonoidHom
  have hg : g (E (if j = 0 then pantsInteriorLeftMeridian else pantsInteriorRightMeridian)) = u := by
    change f (E.symm (E (if j = 0 then pantsInteriorLeftMeridian else pantsInteriorRightMeridian))) = u
    rw [MulEquiv.symm_apply_apply]
    split_ifs <;> assumption
  rw [hb,map_mul,map_mul,map_inv,map_zpow,mul_comm (g b),mul_assoc,mul_inv_cancel,mul_one] at hg
  have hi : n * (g d).toAdd = 1 := by
    have he := congrArg Multiplicative.toAdd hg
    simpa [u,zsmul_eq_mul] using he
  have hunit : IsUnit n := isUnit_of_dvd_one ⟨(g d).toAdd,hi.symm⟩
  refine ⟨b,?_⟩
  rcases Int.isUnit_iff.mp hunit with hn | hn
  · left
    simpa only [hn,zpow_one] using hb
  · right
    simpa only [hn,zpow_neg_one] using hb

/-- Both true fixed finite meridians are the primitive original cusp
generators of distinct labels, up to conjugacy and orientation. -/
theorem reference_labelled_meridians (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) :
    ∃ (E : FundamentalGroup PantsInterior pantsInteriorBasepoint ≃* Deck R.val) (i j : Fin 3),
      i ≠ j ∧
      (∃ b : Deck R.val, E pantsInteriorLeftMeridian = b * P.generator i * b⁻¹ ∨
          E pantsInteriorLeftMeridian = b * (P.generator i)⁻¹ * b⁻¹) ∧
      (∃ b : Deck R.val, E pantsInteriorRightMeridian = b * P.generator j * b⁻¹ ∨
          E pantsInteriorRightMeridian = b * (P.generator j)⁻¹ * b⁻¹) := by
  obtain ⟨e⟩ := reference_pants03_homeomorphic R P pants
  obtain ⟨z,hz⟩ := projection_surjective R.val (e.symm pantsInteriorBasepoint)
  have hz' : e (projection R.val z) = pantsInteriorBasepoint := by rw [hz,e.apply_symm_apply]
  let l := coherentLift_from_meridians R.val (referenceMeridianDeckEquiv R.val z e hz')
  letI : DiscreteTopology (Deck R.val) := R.val.property.1
  letI : DiscreteTopology l.group := lift_discrete (Deck R.val) l
  letI : IsCancelSMul (Deck R.val) ℍ := native_free_of_torsionFree (Deck R.val) R.val.property.2
  letI : IsCancelSMul l.group ℍ := lift_free (Deck R.val) l
  let e' := (liftHomeomorph R.val l).trans e
  have hz'' : e' (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z) =
      pantsInteriorBasepoint := hz'
  obtain ⟨r,k,hr,_,hK⟩ := three_actual_cusp_charts_match l.group e'
    (labelledCusp R.val l P) (labelledCusp_injective R.val l P)
  let i := k.symm 0
  let j := k.symm 1
  have hij : i ≠ j := fun h => Fin.zero_ne_one (k.symm.injective h)
  let E := (modelDeckEquiv l.group z e' pantsInteriorBasepoint hz'').trans l.equivalence
  refine ⟨E,i,j,hij,?_,?_⟩
  · have hi := close_model_meridian_in_label R.val l z e' hz'' P i r hr 0 (by
      change referenceModelEnd r 0 ⊆ _
      simpa only [i,Equiv.apply_symm_apply] using hK i)
    exact reference_meridian_power_is_signed E 0 (P.generator i) hi
  · have hj := close_model_meridian_in_label R.val l z e' hz'' P j r hr 1 (by
      change referenceModelEnd r 1 ⊆ _
      simpa only [j,Equiv.apply_symm_apply] using hK j)
    exact reference_meridian_power_is_signed E 1 (P.generator j) hj

#print axioms reference_labelled_meridians

end WP.V5.Local.BorderedWP.TraceCoordinates
