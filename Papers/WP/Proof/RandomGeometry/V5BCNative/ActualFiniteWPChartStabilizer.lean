import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinMarkedNormalizer
import Papers.WP.Proof.Spectral.Huang.PantsConjugacy.MarkedConjugacy
import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource

/-! The original labelled marked quotient has trivial stabilizers at
points realized by the actual finite Brownian geometry. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups UpperHalfPlane
open Set MeasureTheory
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common
open WP.External WP.External.HyperbolicPacking

namespace WP.V5.Brownian.BC

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}

private theorem actual_origin_marked_stabilizer_eq_bot_of_normalizer
    (ρ : MarkedRepresentation P) (M : GeometricMarkingGroup P) (C : InversePrecompositionAction P M)
    (hDeck : ∀ u : PSL2,
      (∀ a : PSL2, a ∈ ρ.val.hom.range ↔ u * a * u⁻¹ ∈ ρ.val.hom.range) →
      (∀ j, ∃ a : Deck R.val, u * ρ.val.hom (P.generator j) * u⁻¹ =
        ρ.val.hom a * ρ.val.hom (P.generator j) * (ρ.val.hom a)⁻¹) →
      u ∈ ρ.val.hom.range) :
    actualStabilizer P C (toMarkedClass ρ) = ⊥ := by
  let : M.inner.Normal := M.inner_normal
  apply le_antisymm _ bot_le
  intro c hc
  apply Subgroup.mem_bot.mpr
  have hSurj : Function.Surjective (mappingClassOf P M) := QuotientGroup.mk'_surjective M.inner
  obtain ⟨a,rfl⟩ := hSurj c
  let σ : MarkedRepresentation P := ⟨precompose P a ρ,C.admissible a ρ⟩
  have hFixed : toMarkedClass σ = toMarkedClass ρ :=
    (C.on_representatives a ρ).symm.trans hc
  have hEquiv := (WP.V5.Spectral.PantsConjugacyProof.representationConjugate_equivalence R).comap
    (Subtype.val : MarkedRepresentation P → Representation R)
  have hConj := hEquiv.eqvGen_iff.mp (Quot.eqvGen_exact hFixed)
  obtain ⟨u,hU⟩ := hConj
  have hAct (d : Deck R.val) : u * ρ.val.hom d * u⁻¹ = ρ.val.hom (a.val.symm d) := by
    rw [hU d]
    change u * (u⁻¹ * ρ.val.hom (a.val.symm d) * u) * u⁻¹ = _
    group
  have hRange (b : PSL2) : b ∈ ρ.val.hom.range ↔ u * b * u⁻¹ ∈ ρ.val.hom.range := by
    constructor
    · rintro ⟨d,rfl⟩
      exact ⟨a.val.symm d,(hAct d).symm⟩
    · rintro ⟨d,hd⟩
      obtain ⟨e,rfl⟩ := a.val.symm.surjective d
      refine ⟨e,?_⟩
      rw [←hAct] at hd
      exact (MulAut.conj u).injective hd
  have hInv := (M.geometric_mem (a⁻¹).val).mp (a⁻¹).property
  have hLabels (j : Fin n) : ∃ d : Deck R.val, u * ρ.val.hom (P.generator j) * u⁻¹ =
      ρ.val.hom d * ρ.val.hom (P.generator j) * (ρ.val.hom d)⁻¹ := by
    obtain ⟨d,hd⟩ := hInv.1 j
    change a.val.symm (P.generator j) = d * P.generator j * d⁻¹ at hd
    refine ⟨d,?_⟩
    rw [hAct,hd,map_mul,map_mul,map_inv]
  obtain ⟨d,hd⟩ := hDeck u hRange hLabels
  have hInner : a.val.symm = MulAut.conj d := by
    apply MulEquiv.ext
    intro w
    apply ρ.property.faithful
    rw [←hAct,←hd,MulAut.conj_apply,map_mul,map_mul,map_inv]
  have hA : a.val = MulAut.conj d⁻¹ := by
    have h := congrArg MulEquiv.symm hInner
    apply MulEquiv.ext
    intro w
    simpa only [MulEquiv.symm_symm,MulAut.conj_symm_apply,MulAut.conj_apply,inv_inv]
      using DFunLike.congr_fun h w
  exact (QuotientGroup.eq_one_iff a).mpr ((M.inner_mem a).mpr ⟨d⁻¹,hA⟩)

/-- The two original distinguished cusp classes already remove the
isotropy factor of an actual finite Brownian marked WP chart. -/
theorem actual_finite_wp_chart_stabilizer_eq_bot
    (ρ : MarkedRepresentation P) (M : GeometricMarkingGroup P) (C : InversePrecompositionAction P M)
    (t : StrictFiniteTree 0) (S : FiniteRealization t.val)
    (hN : 2 ≤ t.val.1.numLeaves) (b : PSL2) (o r : Fin n) :
    let Λ := actualGroup S.geometry.atlas S.geometry.holonomy
    let i : Fin (t.val.1.numLeaves + 2) := ⟨t.val.1.numLeaves + 1, by omega⟩
    ρ.val.hom.range.map (MulAut.conj b).toMonoidHom = Λ.val.group →
    (∃ d : Deck Λ, b * ρ.val.hom (P.generator o) * b⁻¹ =
      (d : PSL2) * (S.cusps.peripheral.generator i : PSL2) * (d : PSL2)⁻¹) →
    (∃ d : Deck Λ, b * ρ.val.hom (P.generator r) * b⁻¹ =
      (d : PSL2) * (S.cusps.peripheral.generator 0 : PSL2) * (d : PSL2)⁻¹) →
    actualStabilizer P C (toMarkedClass ρ) = ⊥ := by
  intro Λ i hModel hOrig hRoot
  apply actual_origin_marked_stabilizer_eq_bot_of_normalizer ρ M C
  intro u hU hLabels
  let Γ := markedImage ρ
  have hGroup : Γ.val.group.map (MulAut.conj u).toMonoidHom = Γ.val.group := by
    apply Subgroup.ext
    intro z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hU x).mp hx
    · intro hz
      refine ⟨(MulAut.conj u).symm z,?_ ,(MulAut.conj u).apply_symm_apply z⟩
      apply (hU _).mpr
      change MulAut.conj u ((MulAut.conj u).symm z) ∈ ρ.val.hom.range
      rwa [MulEquiv.apply_symm_apply]
  have hB : Γ.val.group.map (MulAut.conj b).toMonoidHom = Λ.val.group := hModel
  have hBack : (Γ.val.group.map (MulAut.conj b).toMonoidHom).map
      (MulAut.conj b⁻¹).toMonoidHom = Γ.val.group := by
    rw [WP.V5.IntrinsicLift.map_conj_comp,inv_mul_cancel]
    have hId : (MulAut.conj (1 : PSL2)).toMonoidHom = MonoidHom.id PSL2 := by
      ext z
      change 1 * z * (1 : PSL2)⁻¹ = z
      simp
    rw [hId,Subgroup.map_id]
  have hC : Λ.val.group.map (MulAut.conj ((b * u) * b⁻¹)).toMonoidHom = Λ.val.group := by
    rw [←hB,←WP.V5.IntrinsicLift.map_conj_comp,hBack,←WP.V5.IntrinsicLift.map_conj_comp,
      hGroup]
  have hLabel (j : Fin n) (k : Fin (t.val.1.numLeaves + 2))
      (hj : ∃ d : Deck Λ, b * ρ.val.hom (P.generator j) * b⁻¹ =
        (d : PSL2) * (S.cusps.peripheral.generator k : PSL2) * (d : PSL2)⁻¹) :
      ∃ d : Deck Λ, (b * u) * ρ.val.hom (P.generator j) * (b * u)⁻¹ =
        (d : PSL2) * (S.cusps.peripheral.generator k : PSL2) * (d : PSL2)⁻¹ := by
    obtain ⟨d,hd⟩ := hj
    obtain ⟨e,he⟩ := hLabels j
    have hMem : b * ρ.val.hom e * b⁻¹ ∈ Deck Λ := by
      change b * ρ.val.hom e * b⁻¹ ∈ Λ.val.group
      rw [←hModel]
      exact ⟨ρ.val.hom e,⟨e,rfl⟩,rfl⟩
    let c : Deck Λ := ⟨b * ρ.val.hom e * b⁻¹,hMem⟩
    refine ⟨c * d,?_⟩
    change _ = ((c : PSL2) * (d : PSL2)) * (S.cusps.peripheral.generator k : PSL2) *
      ((c : PSL2) * (d : PSL2))⁻¹
    calc
      _ = b * (u * ρ.val.hom (P.generator j) * u⁻¹) * b⁻¹ := by group
      _ = (c : PSL2) * (b * ρ.val.hom (P.generator j) * b⁻¹) * (c : PSL2)⁻¹ := by
        rw [he]
        dsimp only [c]
        group
      _ = _ := by rw [hd]; group
  let p (j : Fin n) : Deck Γ := ⟨ρ.val.hom (P.generator j),⟨P.generator j,rfl⟩⟩
  have hO := actual_marked_peripheral_conjugacy_of_shared_psl_surface hC (p o)
    (S.cusps.peripheral.generator i) (S.cusps.peripheral.generator i) hOrig (hLabel o i hOrig)
  have hR := actual_marked_peripheral_conjugacy_of_shared_psl_surface hC (p r)
    (S.cusps.peripheral.generator 0) (S.cusps.peripheral.generator 0) hRoot (hLabel r 0 hRoot)
  have hDeck := actual_finite_marked_psl_normalizer_mem_deck t S hN ((b * u) * b⁻¹) hC hO hR
  change b * u * b⁻¹ ∈ Λ.val.group at hDeck
  rw [←hModel] at hDeck
  obtain ⟨z,hz,hZu⟩ := hDeck
  have he : (MulAut.conj b) z = (MulAut.conj b) u := hZu
  exact (MulAut.conj b).injective he ▸ hz

universe u v w

variable {Ppsi : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u, v} Ppsi}
  {H : WP.External.HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A} {B : SourceBundle A hcomplete} {g m : ℕ} {hs : WP.Stable g m}

/-- A genuine orbital chart centered at a point of trivial marked
isotropy is injective and has its exact original marked FN mass. -/
theorem actual_wp_chart_measure_of_trivial_marked_stabilizer (W : ClassicalWPTypeSource B g m hs)
    (k : ℕ)
    (hSt : actualStabilizer W.referencePeripheral W.markingAction (W.charts.centre k) = ⊥) :
    InjOn W.q (W.charts.domain k) ∧
      (G.wpMeasure g m (fun _ => 0)).restrict (W.q '' W.charts.domain k) =
        ((markedFNMeasure W.fn).restrict (W.charts.domain k)).map W.q := by
  constructor
  · intro x hx y hy hQ
    have he := W.moduli.injective hQ
    obtain ⟨a,ha⟩ := (W.markingAction.orbit_fibres x y).mp he
    have ha' : a ∈ actualStabilizer W.referencePeripheral W.markingAction (W.charts.centre k) := by
      by_contra hn
      exact Set.disjoint_left.mp (W.charts.separated k a hn) ⟨x,hx,ha⟩ hy
    have hOne : a = 1 := Subgroup.mem_bot.mp (hSt ▸ ha')
    subst a
    have hAct := W.markingAction.action.one_smul x
    exact hAct.symm.trans ha
  · have hCard :
        Nat.card (actualStabilizer W.referencePeripheral W.markingAction
          (W.charts.centre k)) = 1 := by
      rw [hSt]
      exact Nat.card_unique
    have h := W.charts.measure_eq k
    rw [hCard,Nat.cast_one,inv_one,one_smul] at h
    exact h

end WP.V5.Brownian.BC
