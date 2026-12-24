import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPCyclicAtlas
import Papers.WP.Proof.Spectral.Funnel.PeripheralClasses.ConjugatePeripheralSystem
import Papers.WP.Proof.Geometry.ParabolicCuspConjugacy
import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.ClassHeight

/-! The actual boundary successor retains the distinguished origin cusp
on the same hyperbolic surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC.CyclicReroot

open Common WP.V5.Brownian.BC.Geometry WP.V5.CuspOpening WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Spectral.MixedPeripheralProof WP.V5.Spectral.ConjugateExponentProof
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.UniformCusps

/-- The actual boundary successor's one physical frame change matches
the old and new folded leaf charts and preserves their common origin
peripheral class. Reversal of its primitive generator is retained. -/
theorem actual_successor_origin_cusp_class (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) :
    let t' : StrictFiniteTree 0 := ⟨successorFiniteTree t.val,
      (successorCoordinates_free_iff t.val.1 t.val.2).mpr t.property⟩
    let E := successorGeometricVertexEquiv t.val
    let A := F.realize t
    let B := F.realize t'
    let Γ := actualGroup A.geometry.atlas A.geometry.holonomy
    let Δ := actualGroup B.geometry.atlas B.geometry.holonomy
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let j : Fin (t'.val.1.numLeaves+2) := ⟨t'.val.1.numLeaves+1,by omega⟩
    ∃ C : PSL2, ∃ hC : (Deck Γ).map (MulAut.conj C).toMonoidHom = Deck Δ,
      (∀ v : Vertex (.inl t.val), IsLeaf (.inl t.val) v →
        C * A.geometry.atlas.chart v = B.geometry.atlas.chart (E v)) ∧
      ∃ b : Deck Δ,
        let p := conjugateDeckEquiv Γ Δ C hC (A.cusps.peripheral.generator i)
        let q := B.cusps.peripheral.generator j
        p = b*q*b⁻¹ ∨ p = b*q⁻¹*b⁻¹ := by
  intro t' E A B Γ Δ i j
  obtain ⟨C,hC,hLeaves⟩ := old_wp_cycle_holonomy_with_leaf_charts t.val t.property
    A.geometry.atlas B.geometry.atlas
  let e := conjugateDeckEquiv Γ Δ C hC
  let P := conjugatePeripheralSystem (Lambda := Δ) A.cusps.peripheral C hC
  let Q := B.cusps.peripheral
  let p := P.generator i
  obtain ⟨r,b,n,_,hp⟩ := (Q.complete p).mp (P.parabolic i)
  have hRoot : p = (b * Q.generator r * b⁻¹)^n :=
    hp.trans (map_zpow (MulAut.conj b) (Q.generator r) n)
  have hNear : p = b*Q.generator r*b⁻¹ ∨ p = b*(Q.generator r)⁻¹*b⁻¹ := by
    rcases primitive_zpow_exponent (b*Q.generator r*b⁻¹) p (P.primitive i).1
      (P.primitive i).2 n hRoot with hn|hn
    · exact Or.inl (by simpa only [hn,zpow_one] using hp)
    · exact Or.inr (by simpa only [hn,zpow_neg_one] using hp)
  have hr : r = j := by
    by_contra hr
    have hLt : r.val < t'.val.1.numLeaves+1 := by
      have hrVal := r.isLt
      have hrNe : r.val ≠ t'.val.1.numLeaves+1 := fun h => hr (Fin.ext h)
      omega
    let k : Fin (t'.val.1.numLeaves+1) := ⟨r.val,hLt⟩
    let w := (B.leafLabels k).val
    let v := E.symm w
    have hvw : E v = w := E.apply_symm_apply _
    have hv : IsLeaf (.inl t.val) v := (old_wp_cycle_isLeaf_iff t.val v).mp
      (hvw ▸ (B.leafLabels k).property)
    obtain ⟨l,hl⟩ := A.leafLabels.surjective ⟨v,hv⟩
    let l' : Fin (t.val.1.numLeaves+2) := ⟨l.val,by omega⟩
    have hlNe : l' ≠ i := by
      intro h
      have hEq : l.val = t.val.1.numLeaves+1 := congrArg Fin.val h
      exact (ne_of_lt l.isLt) hEq
    have hEq : Q.generator r = P.generator l' := by
      apply Subtype.ext
      have hQ : (Q.generator r : PSL2) = foldGenerator B.geometry.atlas w := B.leaf_generator k
      have hA : (A.cusps.peripheral.generator l' : PSL2) =
          foldGenerator A.geometry.atlas v := by
        rw [A.leaf_generator l,show (A.leafLabels l).val = v from congrArg Subtype.val hl]
      change (Q.generator r : PSL2) = (e (A.cusps.peripheral.generator l') : PSL2)
      rw [hQ,conjugateDeckEquiv_coe,hA,←hvw]
      exact (hLeaves v hv).1.symm
    rw [hEq] at hNear
    exact P.distinct l' i hlNe ⟨b,hNear⟩
  refine ⟨C,hC,fun v hv => (hLeaves v hv).2,b,?_⟩
  change p = b*Q.generator j*b⁻¹ ∨ p = b*(Q.generator j)⁻¹*b⁻¹
  simpa only [hr] using hNear

private theorem normalized_height_eq_of_psl_conjugate
    (A B P Q : SL(2,ℝ)) (C : PSL2)
    (hA : inFrame P A = unipotent 1 ∨ inFrame P A = -unipotent 1)
    (hB : inFrame Q B = unipotent 1 ∨ inFrame Q B = -unipotent 1)
    (hConj : C * (QuotientGroup.mk A : PSL2) * C⁻¹ = (QuotientGroup.mk B : PSL2) ∨
      C * (QuotientGroup.mk A : PSL2) * C⁻¹ = (QuotientGroup.mk B : PSL2)⁻¹)
    (z : ℍ) : (P⁻¹ • z).im = (Q⁻¹ • (C • z)).im := by
  let p : PSL2 := QuotientGroup.mk A
  let q : PSL2 := QuotientGroup.mk B
  have hAct : (C*p*C⁻¹) • (C • z) = C • (p • z) := by
    simp only [mul_smul,inv_smul_smul]
  have hDisp : dist z (p • z) = dist (C • z) (q • (C • z)) := by
    calc
      dist z (p • z) = dist (C • z) (C • (p • z)) := ((isometry_smul ℍ C).dist_eq _ _).symm
      _ = _ := by
        rw [←hAct]
        rcases hConj with he|he
        · rw [show C*p*C⁻¹=q from he]
        · rw [show C*p*C⁻¹=q⁻¹ from he]
          calc
            dist (C • z) (q⁻¹ • (C • z)) =
                dist (q • (C • z)) (q • (q⁻¹ • (C • z))) := ((isometry_smul ℍ q).dist_eq _ _).symm
            _ = dist (C • z) (q • (C • z)) := by rw [smul_inv_smul,dist_comm]
  have hLeft : uniformHeight (dist z (p • z) / 2) = (P⁻¹ • z).im := by
    rw [show p = (QuotientGroup.mk A : PSL2) from rfl,mk_smul]
    simpa only [abs_one,div_one] using
      normalized_height_of_parabolic_displacement P A 1 one_ne_zero hA z
  have hRight : uniformHeight (dist (C • z) (q • (C • z)) / 2) = (Q⁻¹ • (C • z)).im := by
    rw [show q = (QuotientGroup.mk B : PSL2) from rfl,mk_smul]
    simpa only [abs_one,div_one] using
      normalized_height_of_parabolic_displacement Q B 1 one_ne_zero hB (C • z)
  rw [←hLeft,←hRight,hDisp]

/-- The same cyclic change of chart preserves the whole family of
normalized physical heights from the old origin horocycles, as
functions of the physical point. Every candidate is matched by the
same deck transport and one actual origin translate. -/
theorem actual_successor_origin_height_family (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) :
    let t' : StrictFiniteTree 0 := ⟨successorFiniteTree t.val,
      (successorCoordinates_free_iff t.val.1 t.val.2).mpr t.property⟩
    let E := successorGeometricVertexEquiv t.val
    let A := F.realize t
    let B := F.realize t'
    let Γ := actualGroup A.geometry.atlas A.geometry.holonomy
    let Δ := actualGroup B.geometry.atlas B.geometry.holonomy
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let j : Fin (t'.val.1.numLeaves+2) := ⟨t'.val.1.numLeaves+1,by omega⟩
    let P : PSL2 := QuotientGroup.mk (A.cusps.atlas.scaling (A.cusps.labels i))
    let Q : PSL2 := QuotientGroup.mk (B.cusps.atlas.scaling (B.cusps.labels j))
    ∃ C : PSL2, ∃ hC : (Deck Γ).map (MulAut.conj C).toMonoidHom = Deck Δ,
      (∀ v : Vertex (.inl t.val), IsLeaf (.inl t.val) v →
        C * A.geometry.atlas.chart v = B.geometry.atlas.chart (E v)) ∧
      ∃ b : Deck Δ, ∀ (a : Deck Γ) (z : ℍ),
        let a' := conjugateDeckEquiv Γ Δ C hC a * b
        ((P⁻¹*(a:PSL2)⁻¹) • z).im = ((Q⁻¹*(a':PSL2)⁻¹) • (C • z)).im := by
  intro t' E A B Γ Δ i j P Q
  obtain ⟨C,hC,hChart,b,hConj⟩ := actual_successor_origin_cusp_class F t
  let e := conjugateDeckEquiv Γ Δ C hC
  let U := A.cusps.atlas.scaling (A.cusps.labels i)
  let V := B.cusps.atlas.scaling (B.cusps.labels j)
  let p := A.cusps.atlas.generator (A.cusps.labels i)
  let q := B.cusps.atlas.generator (B.cusps.labels j)
  let D := (b:PSL2)⁻¹*C
  have hp : (QuotientGroup.mk (p:SL(2,ℝ)):PSL2) = (A.cusps.peripheral.generator i : PSL2) :=
    (A.cusps.lift.projects p).trans (A.cusps.generator_eq i).symm
  have hq : (QuotientGroup.mk (q:SL(2,ℝ)):PSL2) = (B.cusps.peripheral.generator j : PSL2) :=
    (B.cusps.lift.projects q).trans (B.cusps.generator_eq j).symm
  have he : D*(QuotientGroup.mk (p:SL(2,ℝ)):PSL2)*D⁻¹ = QuotientGroup.mk (q:SL(2,ℝ)) ∨
      D*(QuotientGroup.mk (p:SL(2,ℝ)):PSL2)*D⁻¹ = (QuotientGroup.mk (q:SL(2,ℝ)):PSL2)⁻¹ := by
    have hconjP : C*(QuotientGroup.mk (p:SL(2,ℝ)):PSL2)*C⁻¹ =
        (e (A.cusps.peripheral.generator i):PSL2) := by rw [hp,conjugateDeckEquiv_coe]
    have hCalc : D*(QuotientGroup.mk (p:SL(2,ℝ)):PSL2)*D⁻¹ =
        (b:PSL2)⁻¹*(e (A.cusps.peripheral.generator i):PSL2)*(b:PSL2) := by
      rw [←hconjP]
      dsimp only [D]
      group
    rw [hCalc,hq]
    change _ = _ ∨ _ = _
    change e (A.cusps.peripheral.generator i) = b*B.cusps.peripheral.generator j*b⁻¹ ∨
      e (A.cusps.peripheral.generator i) = b*(B.cusps.peripheral.generator j)⁻¹*b⁻¹ at hConj
    rcases hConj with h|h
    · left
      have he := congrArg Subtype.val h
      rw [he]
      simp only [Subgroup.coe_mul,Subgroup.coe_inv]
      group
    · right
      have he := congrArg Subtype.val h
      rw [he]
      simp only [Subgroup.coe_mul,Subgroup.coe_inv]
      group
  have hA : inFrame U (p:SL(2,ℝ)) = unipotent 1 ∨ inFrame U (p:SL(2,ℝ)) = -unipotent 1 :=
    generator_signed_frame A.cusps (A.cusps.labels i)
  have hB : inFrame V (q:SL(2,ℝ)) = unipotent 1 ∨ inFrame V (q:SL(2,ℝ)) = -unipotent 1 :=
    generator_signed_frame B.cusps (B.cusps.labels j)
  refine ⟨C,hC,hChart,b,fun a z => ?_⟩
  change ((P⁻¹*(a:PSL2)⁻¹) • z).im = ((Q⁻¹*((e a*b:Deck Δ):PSL2)⁻¹) • (C • z)).im
  have h := normalized_height_eq_of_psl_conjugate p q U V D hA hB he ((a:PSL2)⁻¹ • z)
  have hD : D • ((a:PSL2)⁻¹ • z) = (((e a*b:Deck Δ):PSL2)⁻¹) • (C • z) := by
    rw [←mul_smul,←mul_smul]
    congr 1
    rw [Subgroup.coe_mul,conjugateDeckEquiv_coe]
    dsimp only [D]
    group
  rw [hD] at h
  change (P⁻¹ • ((a:PSL2)⁻¹ • z)).im =
    (Q⁻¹ • ((((e a*b:Deck Δ):PSL2)⁻¹) • (C • z))).im at h
  simpa only [mul_smul] using h

end WP.V5.Brownian.BC.CyclicReroot
