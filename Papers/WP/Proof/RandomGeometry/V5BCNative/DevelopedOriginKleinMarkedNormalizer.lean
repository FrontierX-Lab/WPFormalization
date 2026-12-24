import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinPSLDecoder

/-! Fixing the original two distinguished cusp classes removes the
automorphism ambiguity on the actual finite developed quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC
open Common OpeningHead SideDevelopment WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Spectral.QuotientConjugacyProof

/-- The actual normalized isometry fixing both original marked cusp
orbits is a deck transformation. The first ordered cubic chart fixes
its action on the whole physical upper half-plane. -/
theorem actual_finite_marked_origin_isometry_is_deck (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (A : SL(2, ℝ)) (e : R.cusps.lift.group ≃* R.cusps.lift.group)
    (he : ∀ (a : R.cusps.lift.group) (z : ℍ),
      (e a : SL(2, ℝ)) • (A • z) = A • ((a : SL(2, ℝ)) • z)) :
    let i : Fin (t.val.1.numLeaves + 2) := ⟨t.val.1.numLeaves + 1, by omega⟩
    let P := R.cusps.atlas.scaling (R.cusps.labels i)
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
    let v := rootVertex (.inl t.val)
    K (originKleinPole P⁻¹) = originKleinPole P⁻¹ →
    (∃ d : R.cusps.lift.group, K (finiteOriginKleinTileCorner t R (v, 1) 2) =
      finiteOriginKleinTileCorner t R (v, d) 2) →
    ∃ d : R.cusps.lift.group,
      (QuotientGroup.mk A : PSL2) = (R.cusps.lift.equivalence d : PSL2) := by
  intro i P K v hPole hRoot
  obtain ⟨d,hD⟩ := actual_origin_marked_root_tiles_transport t t R R hN hN A e he hPole hRoot
  let w := oldOpeningAdjacentVertex t.val
  let J := finiteOriginKleinChart t R w
  have hAct := actual_origin_ordered_chart_action_transport t t R R A (w, 1) (w, d)
    (fun k => (hD k).2)
  have hEq (z : ℍ) : A • z = (d : SL(2, ℝ)) • z := by
    have h := hAct (J⁻¹ • z)
    change A • (((1 : SL(2, ℝ)) * J) • (J⁻¹ • z)) =
      ((d : SL(2, ℝ)) * J) • (J⁻¹ • z) at h
    simpa only [one_mul,mul_smul,smul_inv_smul] using h
  have hPSL (z : ℍ) : (QuotientGroup.mk A : PSL2) • z =
      (QuotientGroup.mk (d : SL(2, ℝ)) : PSL2) • z := by
    rw [mk_smul,mk_smul]
    exact hEq z
  refine ⟨d,?_⟩
  rw [←R.cusps.lift.projects]
  exact psl_eq_of_agree_two _ _ (sidePoint 2 0) (sidePoint 2 1)
    (fun h => zero_ne_one (sidePoint_injective 2 h)) (hPSL _) (hPSL _)

/-- In the actual PSL lift of a finite Brownian surface, a deck
normalizer preserving both distinguished cusp classes is a deck element. -/
theorem actual_finite_marked_psl_normalizer_mem_deck (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) (a : PSL2) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let i : Fin (t.val.1.numLeaves + 2) := ⟨t.val.1.numLeaves + 1, by omega⟩
    Γ.val.group.map (MulAut.conj a).toMonoidHom = Γ.val.group →
    (∃ d : Deck Γ, a * (R.cusps.peripheral.generator i : PSL2) * a⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator i : PSL2) * (d : PSL2)⁻¹) →
    (∃ d : Deck Γ, a * (R.cusps.peripheral.generator 0 : PSL2) * a⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator 0 : PSL2) * (d : PSL2)⁻¹) →
    a ∈ Deck Γ := by
  intro Γ i hGroup hOrig hRoot
  obtain ⟨A,d,e,hA,he,hPole,hOld⟩ :=
    actual_finite_marked_psl_conjugacy_normalized t t R R a hGroup hOrig hRoot
  obtain ⟨b,hB⟩ := actual_finite_marked_origin_isometry_is_deck t R hN A e he hPole hOld
  have ha : a = (d : PSL2) * (R.cusps.lift.equivalence b : PSL2) := by
    rw [←hB,hA,mul_inv_cancel_left]
  rw [ha]
  exact (Deck Γ).mul_mem d.property (R.cusps.lift.equivalence b).property

/-- Once a complete original finite tree is identified, two PSL frame
realizations of a shared marked surface match each actual cusp label. -/
theorem actual_finite_label_eq_of_shared_marked_psl_surface (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (Γ : SurfaceGroup) (p q r : Deck Γ) (a b : PSL2)
    (i j : Fin (t.val.1.numLeaves + 2)) :
    let Λ := actualGroup R.geometry.atlas R.geometry.holonomy
    let n : Fin (t.val.1.numLeaves + 2) := ⟨t.val.1.numLeaves + 1, by omega⟩
    Γ.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group →
    Γ.val.group.map (MulAut.conj b).toMonoidHom = Λ.val.group →
    (∃ d : Deck Λ, a * (p : PSL2) * a⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator n : PSL2) * (d : PSL2)⁻¹) →
    (∃ d : Deck Λ, b * (p : PSL2) * b⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator n : PSL2) * (d : PSL2)⁻¹) →
    (∃ d : Deck Λ, a * (q : PSL2) * a⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator 0 : PSL2) * (d : PSL2)⁻¹) →
    (∃ d : Deck Λ, b * (q : PSL2) * b⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator 0 : PSL2) * (d : PSL2)⁻¹) →
    (∃ d : Deck Λ, a * (r : PSL2) * a⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator i : PSL2) * (d : PSL2)⁻¹) →
    (∃ d : Deck Λ, b * (r : PSL2) * b⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator j : PSL2) * (d : PSL2)⁻¹) →
    i = j := by
  intro Λ n hA hB hAp hBp hAq hBq hAr hBr
  have hInv := conjugate_map_inverse Γ Λ a hA
  have hGroup : Λ.val.group.map (MulAut.conj (b * a⁻¹)).toMonoidHom = Λ.val.group := by
    rw [←WP.V5.IntrinsicLift.map_conj_comp,hInv,hB]
  let u := R.cusps.peripheral.generator n
  let v := R.cusps.peripheral.generator 0
  have hC := actual_finite_marked_psl_normalizer_mem_deck t R hN (b * a⁻¹) hGroup
    (actual_marked_peripheral_conjugacy_of_shared_psl_surface hGroup p u u hAp hBp)
    (actual_marked_peripheral_conjugacy_of_shared_psl_surface hGroup q v v hAq hBq)
  let c : Deck Λ := ⟨b * a⁻¹,hC⟩
  obtain ⟨d,hd⟩ := actual_marked_peripheral_conjugacy_of_shared_psl_surface hGroup r
    (R.cusps.peripheral.generator i) (R.cusps.peripheral.generator j) hAr hBr
  let e := d⁻¹ * c
  have hEq : R.cusps.peripheral.generator j = e * R.cusps.peripheral.generator i * e⁻¹ := by
    apply Subtype.ext
    change (R.cusps.peripheral.generator j : PSL2) =
      ((d⁻¹ * c : Deck Λ) : PSL2) * (R.cusps.peripheral.generator i : PSL2) *
        (((d⁻¹ * c : Deck Λ) : PSL2))⁻¹
    change (c : PSL2) * (R.cusps.peripheral.generator i : PSL2) * (c : PSL2)⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator j : PSL2) * (d : PSL2)⁻¹ at hd
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev]
    have hh : (d : PSL2)⁻¹ * ((c : PSL2) * (R.cusps.peripheral.generator i : PSL2) * (c : PSL2)⁻¹) *
        (d : PSL2) = (R.cusps.peripheral.generator j : PSL2) := by rw [hd]; group
    rw [←hh]
    group
  by_contra hNe
  exact R.cusps.peripheral.distinct i j hNe ⟨e,Or.inl hEq⟩

end WP.V5.Brownian.BC
