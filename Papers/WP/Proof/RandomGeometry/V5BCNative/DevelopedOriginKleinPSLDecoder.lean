import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinPeripheralTransport
import Papers.WP.Proof.Local.IntrinsicLift.CoreGroups

/-! Actual PSL deck- and peripheral-conjugacy data identify the
original literal finite Brownian tree, in the representation used by
the finite WP dictionary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Spectral.ConjugateExponentProof
open WP.V5.Spectral.QuotientConjugacyProof

private theorem deck_map_inner_eq_self (Γ : SurfaceGroup) (b : Deck Γ) :
    Γ.val.group.map (MulAut.conj (b : PSL2)⁻¹).toMonoidHom = Γ.val.group := by
  apply Subgroup.ext
  intro g
  constructor
  · rintro ⟨a,ha,rfl⟩
    change (b : PSL2)⁻¹ * a * (b : PSL2)⁻¹⁻¹ ∈ Γ.val.group
    exact Γ.val.group.mul_mem (Γ.val.group.mul_mem (Γ.val.group.inv_mem b.property) ha)
      (Γ.val.group.inv_mem (Γ.val.group.inv_mem b.property))
  · intro hg
    refine ⟨(b : PSL2) * g * (b : PSL2)⁻¹,
      Γ.val.group.mul_mem (Γ.val.group.mul_mem b.property hg) (Γ.val.group.inv_mem b.property),?_⟩
    change (b : PSL2)⁻¹ * ((b : PSL2) * g * (b : PSL2)⁻¹) * (b : PSL2)⁻¹⁻¹ = g
    group

/-- Normalize the genuine PSL deck conjugacy at the chosen origin
pole and retain the old-root peripheral orbit in the coherent lifts. -/
theorem actual_finite_marked_psl_conjugacy_normalized (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val)
    (a : PSL2) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let Λ := actualGroup S.geometry.atlas S.geometry.holonomy
    let i : Fin (t.val.1.numLeaves + 2) := ⟨t.val.1.numLeaves + 1, by omega⟩
    let j : Fin (s.val.1.numLeaves + 2) := ⟨s.val.1.numLeaves + 1, by omega⟩
    Γ.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group →
    (∃ d : Deck Λ, a * (R.cusps.peripheral.generator i : PSL2) * a⁻¹ =
      (d : PSL2) * (S.cusps.peripheral.generator j : PSL2) * (d : PSL2)⁻¹) →
    (∃ d : Deck Λ, a * (R.cusps.peripheral.generator 0 : PSL2) * a⁻¹ =
      (d : PSL2) * (S.cusps.peripheral.generator 0 : PSL2) * (d : PSL2)⁻¹) →
    ∃ (A : SL(2, ℝ)) (d : Deck Λ) (e : R.cusps.lift.group ≃* S.cusps.lift.group),
      let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
      let P := R.cusps.atlas.scaling (R.cusps.labels i)
      let Q := S.cusps.atlas.scaling (S.cusps.labels j)
      (QuotientGroup.mk A : PSL2) = (d : PSL2)⁻¹ * a ∧
      (∀ (g : R.cusps.lift.group) (z : ℍ),
        (e g : SL(2, ℝ)) • (A • z) = A • ((g : SL(2, ℝ)) • z)) ∧
      K (originKleinPole P⁻¹) = originKleinPole Q⁻¹ ∧
      ∃ f : S.cusps.lift.group,
        K (finiteOriginKleinTileCorner t R (rootVertex (.inl t.val), 1) 2) =
          finiteOriginKleinTileCorner s S (rootVertex (.inl s.val), f) 2 := by
  intro Γ Λ i j hGroup hOrig hRoot
  obtain ⟨d,hd⟩ := hOrig
  obtain ⟨b,hb⟩ := hRoot
  let f := S.cusps.lift.equivalence.symm ((d⁻¹ * b : Deck Λ))
  let c := (d : PSL2)⁻¹ * a
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective c
  have hAdjust (u v : PSL2) (g : Deck Λ)
      (h : a * u * a⁻¹ = (g : PSL2) * v * (g : PSL2)⁻¹) :
      c * u * c⁻¹ = (d⁻¹ * g : Deck Λ).val * v * (d⁻¹ * g : Deck Λ).val⁻¹ := by
    have he : c * u * c⁻¹ = (d : PSL2)⁻¹ * (a * u * a⁻¹) * (d : PSL2) := by
      dsimp only [c]
      group
    rw [he,h]
    simp only [Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have hOrig' : c * (R.cusps.peripheral.generator i : PSL2) * c⁻¹ =
      (S.cusps.peripheral.generator j : PSL2) := by
    have h := hAdjust _ _ d hd
    simp only [inv_mul_cancel,Subgroup.coe_one,one_mul,inv_one,mul_one] at h
    exact h
  have hRoot' : c * (R.cusps.peripheral.generator 0 : PSL2) * c⁻¹ =
      (S.cusps.lift.equivalence f : PSL2) * (S.cusps.peripheral.generator 0 : PSL2) *
        (S.cusps.lift.equivalence f : PSL2)⁻¹ := by
    change _ = (S.cusps.lift.equivalence (S.cusps.lift.equivalence.symm (d⁻¹ * b)) : PSL2) *
      (S.cusps.peripheral.generator 0 : PSL2) *
        (S.cusps.lift.equivalence (S.cusps.lift.equivalence.symm (d⁻¹ * b)) : PSL2)⁻¹
    rw [S.cusps.lift.equivalence.apply_symm_apply]
    exact hAdjust _ _ b hb
  have hGroup' : Γ.val.group.map (MulAut.conj (QuotientGroup.mk A : PSL2)).toMonoidHom =
      Λ.val.group := by
    rw [hA,←WP.V5.IntrinsicLift.map_conj_comp,hGroup]
    exact deck_map_inner_eq_self Λ d
  obtain ⟨e,he⟩ :=
    actual_coherent_lift_equivariance_of_psl_conjugacy R.cusps.lift S.cusps.lift A hGroup'
  have hPole := actual_labelled_cusp_klein_pole_transport_of_conjugacy R.cusps S.cusps i j A 1 (by
    simp only [hA,map_one,Subgroup.coe_one,one_mul,inv_one,mul_one]
    exact hOrig')
  have hLeaf := actual_labelled_cusp_klein_pole_transport_of_conjugacy R.cusps S.cusps 0 0 A f (by
    rw [hA]
    exact hRoot')
  let P := R.cusps.atlas.scaling (R.cusps.labels i)
  let Q := S.cusps.atlas.scaling (S.cusps.labels j)
  let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
  have hP : K (originKleinPole P⁻¹) = originKleinPole Q⁻¹ := by
    simpa only [inv_one,Subgroup.coe_one,mul_one] using hPole
  let x := rootVertex (.inl t.val)
  let y := rootVertex (.inl s.val)
  have hR : K (finiteOriginKleinTileCorner t R (x, 1) 2) =
      finiteOriginKleinTileCorner s S (y, f) 2 := by
    change K (finiteOriginKleinTileCorner t R (rootVertex (.inl t.val), 1) 2) =
      finiteOriginKleinTileCorner s S (rootVertex (.inl s.val), f) 2
    rw [←R.rootLabel,←S.rootLabel,finite_origin_folded_apex_eq_labelled_cusp_pole,
      finite_origin_folded_apex_eq_labelled_cusp_pole]
    change K (originKleinPole ((R.cusps.atlas.scaling (R.cusps.labels 0))⁻¹ *
      ((1 : R.cusps.lift.group)⁻¹ : SL(2, ℝ)))) =
      originKleinPole ((S.cusps.atlas.scaling (S.cusps.labels 0))⁻¹ *
        ((f⁻¹ : S.cusps.lift.group) : SL(2, ℝ)))
    simpa only [inv_one,Subgroup.coe_one,mul_one] using hLeaf
  exact ⟨A,d,e,hA,he,hP,f,hR⟩

/-- Literal conjugacy of actual PSL deck groups and the two original
distinguished primitive classes determines the original finite tree. -/
theorem actual_finite_tree_injective_of_psl_cusp_conjugacy (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val)
    (hN : 2 ≤ t.val.1.numLeaves) (hN' : 2 ≤ s.val.1.numLeaves) (a : PSL2) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let Λ := actualGroup S.geometry.atlas S.geometry.holonomy
    let i : Fin (t.val.1.numLeaves + 2) := ⟨t.val.1.numLeaves + 1, by omega⟩
    let j : Fin (s.val.1.numLeaves + 2) := ⟨s.val.1.numLeaves + 1, by omega⟩
    Γ.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group →
    (∃ d : Deck Λ, a * (R.cusps.peripheral.generator i : PSL2) * a⁻¹ =
      (d : PSL2) * (S.cusps.peripheral.generator j : PSL2) * (d : PSL2)⁻¹) →
    (∃ d : Deck Λ, a * (R.cusps.peripheral.generator 0 : PSL2) * a⁻¹ =
      (d : PSL2) * (S.cusps.peripheral.generator 0 : PSL2) * (d : PSL2)⁻¹) →
    t = s := by
  intro Γ Λ i j hGroup hOrig hRoot
  obtain ⟨A,_,e,_,he,hPole,hOld⟩ :=
    actual_finite_marked_psl_conjugacy_normalized t s R S a hGroup hOrig hRoot
  exact actual_origin_marked_finite_tree_injective t s R S hN hN' A e he hPole hOld

/-- Two literal PSL descriptions of one marked peripheral class
give the corresponding peripheral conjugacy between their images. -/
theorem actual_marked_peripheral_conjugacy_of_shared_psl_surface
    {Γ Λ Δ : SurfaceGroup} {a b : PSL2}
    (hConj : Λ.val.group.map (MulAut.conj (b * a⁻¹)).toMonoidHom = Δ.val.group)
    (p : Deck Γ) (q : Deck Λ) (r : Deck Δ)
    (hA : ∃ d : Deck Λ, a * (p : PSL2) * a⁻¹ = (d : PSL2) * (q : PSL2) * (d : PSL2)⁻¹)
    (hB : ∃ d : Deck Δ, b * (p : PSL2) * b⁻¹ = (d : PSL2) * (r : PSL2) * (d : PSL2)⁻¹) :
    ∃ d : Deck Δ,
      (b * a⁻¹) * (q : PSL2) * (b * a⁻¹)⁻¹ = (d : PSL2) * (r : PSL2) * (d : PSL2)⁻¹ := by
  obtain ⟨c,hc⟩ := hA
  obtain ⟨d,hd⟩ := hB
  let f := conjugateDeckEquiv Λ Δ (b * a⁻¹) hConj
  let e := (f c)⁻¹ * d
  have hf : (f c : PSL2) = (b * a⁻¹) * (c : PSL2) * (b * a⁻¹)⁻¹ := rfl
  have hQ : (q : PSL2) = (c : PSL2)⁻¹ * (a * (p : PSL2) * a⁻¹) * (c : PSL2) := by
    rw [hc]
    group
  refine ⟨e,?_⟩
  change _ = ((f c)⁻¹ * d : Deck Δ).val * (r : PSL2) * ((f c)⁻¹ * d : Deck Δ).val⁻¹
  rw [hQ]
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,hf]
  have hB' : (r : PSL2) = (d : PSL2)⁻¹ * (b * (p : PSL2) * b⁻¹) * (d : PSL2) := by
    rw [hd]
    group
  rw [hB']
  group

/-- Two actual encodings of the same two-cusp marked PSL surface
have the same literal original finite angle tree. -/
theorem actual_finite_tree_eq_of_shared_marked_psl_surface (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val)
    (hN : 2 ≤ t.val.1.numLeaves) (hN' : 2 ≤ s.val.1.numLeaves)
    (Γ : SurfaceGroup) (p q : Deck Γ) (a b : PSL2) :
    let Λ := actualGroup R.geometry.atlas R.geometry.holonomy
    let Δ := actualGroup S.geometry.atlas S.geometry.holonomy
    let i : Fin (t.val.1.numLeaves + 2) := ⟨t.val.1.numLeaves + 1, by omega⟩
    let j : Fin (s.val.1.numLeaves + 2) := ⟨s.val.1.numLeaves + 1, by omega⟩
    Γ.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group →
    Γ.val.group.map (MulAut.conj b).toMonoidHom = Δ.val.group →
    (∃ d : Deck Λ, a * (p : PSL2) * a⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator i : PSL2) * (d : PSL2)⁻¹) →
    (∃ d : Deck Δ, b * (p : PSL2) * b⁻¹ =
      (d : PSL2) * (S.cusps.peripheral.generator j : PSL2) * (d : PSL2)⁻¹) →
    (∃ d : Deck Λ, a * (q : PSL2) * a⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator 0 : PSL2) * (d : PSL2)⁻¹) →
    (∃ d : Deck Δ, b * (q : PSL2) * b⁻¹ =
      (d : PSL2) * (S.cusps.peripheral.generator 0 : PSL2) * (d : PSL2)⁻¹) →
    t = s := by
  intro Λ Δ i j hA hB hAp hBp hAq hBq
  have hInv := conjugate_map_inverse Γ Λ a hA
  have hGroup : Λ.val.group.map (MulAut.conj (b * a⁻¹)).toMonoidHom = Δ.val.group := by
    rw [←WP.V5.IntrinsicLift.map_conj_comp,hInv,hB]
  exact actual_finite_tree_injective_of_psl_cusp_conjugacy t s R S hN hN' (b * a⁻¹) hGroup
    (actual_marked_peripheral_conjugacy_of_shared_psl_surface hGroup p
      (R.cusps.peripheral.generator i) (S.cusps.peripheral.generator j) hAp hBp)
    (actual_marked_peripheral_conjugacy_of_shared_psl_surface hGroup q
      (R.cusps.peripheral.generator 0) (S.cusps.peripheral.generator 0) hAq hBq)

end WP.V5.Brownian.BC
