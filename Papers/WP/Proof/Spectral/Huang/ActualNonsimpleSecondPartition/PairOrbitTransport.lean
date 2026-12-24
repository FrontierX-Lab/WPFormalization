import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairCoreKernel
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairReadout
import Papers.WP.Proof.Local.FrameConjugacy.Deck

/-! Exact transport of the two actual primitive classes between
conjugate representatives of the same finite-core holonomy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

namespace WP.V5.NSSecond

open Set MeasureTheory
open WP.External WP.External.ShortFillingGeometry WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FrameConjugacy
open WP.V5.Local.BasedCarrier WP.V5.Local.FullWordCut WP.V5.Local.AxisIntersection
open WP.V5.Local.RootClosed WP.V5.Local.WordLines
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ReindexedCut WP.V5.ActualCutFibres
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ Δ : SurfaceGroup) (C : PSL2)
  (hC : Γ.val.group.map (MulAut.conj C).toMonoidHom = Δ.val.group)

local notation "e" => deckEquiv Γ Δ C hC

include hC in
private theorem simple_trace_conjugate_forward (a : PSL2) (h : hasSimpleWaistTrace Γ a) :
    hasSimpleWaistTrace Δ (C*a*C⁻¹) := by
  intro d hd hMeet
  rw [← hC] at hd
  obtain ⟨b,hb,rfl⟩ := hd
  change (axisSet (C*a*C⁻¹) ∩ axisSet ((C*b*C⁻¹)*(C*a*C⁻¹)*(C*b*C⁻¹)⁻¹)).Nonempty at hMeet
  rw [show (C*b*C⁻¹)*(C*a*C⁻¹)*(C*b*C⁻¹)⁻¹ = C*(b*a*b⁻¹)*C⁻¹ by group,
    axisSet_conjugate,axisSet_conjugate,← image_inter (isometry_smul ℍ C).injective] at hMeet
  obtain ⟨n,hn⟩ := h b hb (Set.image_nonempty.mp hMeet)
  refine ⟨n,?_⟩
  change C*b*C⁻¹ = (C*a*C⁻¹)^n
  rw [hn]
  exact map_zpow (MulAut.conj C) a n

include hC in
private theorem conjugate_deck_groups_symm :
    Δ.val.group.map (MulAut.conj C⁻¹).toMonoidHom = Γ.val.group := by
  rw [← hC,Subgroup.map_map]
  have hc : (MulAut.conj C⁻¹).toMonoidHom.comp (MulAut.conj C).toMonoidHom = MonoidHom.id PSL2 := by
    apply MonoidHom.ext
    intro a
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,MonoidHom.id_apply]
    group
  rw [hc,Subgroup.map_id]

include hC in
private theorem has_simple_trace_conjugate_iff (a : PSL2) :
    hasSimpleWaistTrace Δ (C*a*C⁻¹) ↔ hasSimpleWaistTrace Γ a := by
  constructor
  · intro h
    have hBack := simple_trace_conjugate_forward Δ Γ C⁻¹
      (conjugate_deck_groups_symm Γ Δ C hC) (C*a*C⁻¹) h
    rwa [show C⁻¹*(C*a*C⁻¹)*(C⁻¹)⁻¹ = a by group] at hBack
  · exact simple_trace_conjugate_forward Γ Δ C hC a

private def conjugate_pair_axis (a : PSLAxis Γ) : PSLAxis Δ where
  deck := e a.deck
  axis := fun t => C • a.axis t
  isometry := (isometry_smul ℍ C).comp a.isometry
  period := a.period
  period_pos := a.period_pos
  translates t := by
    change (C * (a.deck : PSL2) * C⁻¹) • (C • a.axis t) = C • a.axis (t+a.period)
    rw [← mul_smul,mul_assoc,inv_mul_cancel,mul_one,mul_smul,a.translates]
  primitive b m hm hb := by
    apply a.primitive ((e).symm b) m hm
    rw [← map_pow, hb, MulEquiv.symm_apply_apply]

private theorem psl_axis_is_axial {Θ : SurfaceGroup} (a : PSLAxis Θ) :
    IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩

private theorem psl_axis_length {Θ : SurfaceGroup} (a : PSLAxis Θ) :
    pslWaistLength (a.deck : PSL2) = a.period :=
  pslWaistLength_eq_period _ _ a.isometry a.period a.period_pos a.translates

private theorem psl_class_transport {Θ Λ : SurfaceGroup} (f : Deck Θ ≃* Deck Λ)
    (a a' : Deck Θ) (h : pslConjugateOrInverse a a') :
    pslConjugateOrInverse (f a) (f a') := by
  obtain ⟨d,hd|hd⟩ := h
  · exact ⟨f d,Or.inl (by simpa only [map_mul,map_inv] using congrArg f hd)⟩
  · exact ⟨f d,Or.inr (by simpa only [map_mul,map_inv] using congrArg f hd)⟩

private def transported_canonical_deck (a : Deck Γ) : Deck Δ :=
  (exists_canonicalDeckRepresentative (e a)).choose

private theorem transported_canonical_deck_spec (a : Deck Γ) :
    pslConjugateOrInverse (e a) (transported_canonical_deck Γ Δ C hC a) ∧
      canonicalDeckRepresentative Δ (transported_canonical_deck Γ Δ C hC a) :=
  (exists_canonicalDeckRepresentative (e a)).choose_spec

set_option maxHeartbeats 1800000 in
-- The short-class test unfolds the conjugate axis and its canonical representative.
private theorem transported_canonical_deck_short (a : Deck Γ) {T : ℝ}
    (ha : (Γ, (a : PSL2)) ∈ nativeNonsimpleClassShort T) :
    let b := transported_canonical_deck Γ Δ C hC a
    (Δ, (b : PSL2)) ∈ nativeNonsimpleClassShort T ∧
      pslWaistLength (b : PSL2) = pslWaistLength (a : PSL2) := by
  let b := transported_canonical_deck Γ Δ C hC a
  obtain ⟨x,hx⟩ := exists_axis_of_native_short ha
  have hx' : x.deck = a := Subtype.ext hx
  let y := conjugate_pair_axis Γ Δ C hC x
  have hy : y.deck = e a := congrArg e hx'
  have hRelated := (transported_canonical_deck_spec Γ Δ C hC a).1
  obtain ⟨z,hz,hL⟩ := exists_axis_of_related_deck y b (hy.symm ▸ hRelated)
  have hLength : pslWaistLength (b : PSL2) = pslWaistLength (a : PSL2) := by
    rw [← hz,← hx',psl_axis_length z,psl_axis_length x,hL]
    rfl
  have hSimple := (hasSimpleWaistTrace_of_conjugateOrInverse hRelated).trans
    (has_simple_trace_conjugate_iff Γ Δ C hC (a : PSL2))
  have hPrim := (native_primitive_iff_psl _ _).mp (axis_native_primitive _ z)
  have hPrim' : IsPrimitiveIn Δ.val.group (b : PSL2) := by rw [← hz]; exact hPrim
  have hAx : IsAxial (b : PSL2) := by rw [← hz]; exact psl_axis_is_axial z
  refine ⟨⟨hPrim',hAx,?_ ,
    (transported_canonical_deck_spec Γ Δ C hC a).2,hLength.trans_le ha.2.2.2.2⟩,hLength⟩
  exact fun hs => ha.2.2.1 (hSimple.mp hs)

/-- One copy of each physical ordered pair filling this exact rooted core. -/
abbrev CanonicalFullCorePair (Γ : CoreGroup) (T : ℝ) :=
  {p : Deck Γ.val × Deck Γ.val // ((Γ, (p.1 : PSL2)), (p.2 : PSL2)) ∈ nativeFullCorePairs T}

private def two_deck_axes {Θ : SurfaceGroup} (a b : Deck Θ) : Fin 2 → Deck Θ :=
  Fin.cons a (fun _ => b)

private theorem two_deck_axes_coe {Θ : SurfaceGroup} (a b : Deck Θ) :
    (fun i => (two_deck_axes a b i : PSL2)) = Fin.cons (a : PSL2) (fun _ => (b : PSL2)) := by
  funext i
  fin_cases i <;> rfl

private theorem pair_axes_meet_of_independent_classes {Θ : SurfaceGroup} (a b c d : PSLAxis Θ)
    (ha : pslConjugateOrInverse a.deck c.deck) (hb : pslConjugateOrInverse b.deck d.deck) :
    pairAxesMeet Θ (c.deck : PSL2) (d.deck : PSL2) ↔
      pairAxesMeet Θ (a.deck : PSL2) (b.deck : PSL2) := by
  rw [pairAxesMeet_iff_pslAxisTrace,pairAxesMeet_iff_pslAxisTrace,
    ← pslAxisTrace_eq_of_conjugateOrInverse a c ha,← pslAxisTrace_eq_of_conjugateOrInverse b d hb]

set_option maxHeartbeats 1800000 in
-- The two axes and their filling condition use dependent subtype equalities.
private theorem transported_canonical_pair_mem (Γ₀ Δ₀ : CoreGroup) (g : PSL2)
    (hg : Γ₀.val.val.group.map (MulAut.conj g).toMonoidHom = Δ₀.val.val.group) (T : ℝ)
    (q : CanonicalFullCorePair Γ₀ T) :
    let a := q.val.1
    let b := q.val.2
    let c := transported_canonical_deck Γ₀.val Δ₀.val g hg a
    let d := transported_canonical_deck Γ₀.val Δ₀.val g hg b
    ((Δ₀, (c : PSL2)), (d : PSL2)) ∈ nativeFullCorePairs T := by
  let a := q.val.1
  let b := q.val.2
  let f := deckEquiv Γ₀.val Δ₀.val g hg
  let c := transported_canonical_deck Γ₀.val Δ₀.val g hg a
  let d := transported_canonical_deck Γ₀.val Δ₀.val g hg b
  have hp := q.property
  change ((Γ₀.val, (a : PSL2)), (b : PSL2)) ∈ nativeIntersectingClassPairs T ∧
    componentCoreFull Γ₀.val (exactAxisWords (Fin.cons (a : PSL2) (fun _ => (b : PSL2)))) at hp
  have hc := (transported_canonical_deck_short Γ₀.val Δ₀.val g hg a hp.1.1).1
  have hd := (transported_canonical_deck_short Γ₀.val Δ₀.val g hg b hp.1.2.1).1
  have hca := (transported_canonical_deck_spec Γ₀.val Δ₀.val g hg a).1
  have hdb := (transported_canonical_deck_spec Γ₀.val Δ₀.val g hg b).1
  obtain ⟨a₀,ha₀⟩ := exists_axis_of_native_short hp.1.1
  obtain ⟨b₀,hb₀⟩ := exists_axis_of_native_short hp.1.2.1
  obtain ⟨c₀,hc₀⟩ := exists_axis_of_native_short hc
  obtain ⟨d₀,hd₀⟩ := exists_axis_of_native_short hd
  let a₁ := conjugate_pair_axis Γ₀.val Δ₀.val g hg a₀
  let b₁ := conjugate_pair_axis Γ₀.val Δ₀.val g hg b₀
  have ha₁ : (a₁.deck : PSL2) = (f a : PSL2) := by
    change g*(a₀.deck : PSL2)*g⁻¹ = g*(a : PSL2)*g⁻¹
    rw [ha₀]
  have hb₁ : (b₁.deck : PSL2) = (f b : PSL2) := by
    change g*(b₀.deck : PSL2)*g⁻¹ = g*(b : PSL2)*g⁻¹
    rw [hb₀]
  have hRelatedA : pslConjugateOrInverse a₁.deck c₀.deck := by
    rw [Subtype.ext ha₁,Subtype.ext hc₀]
    exact hca
  have hRelatedB : pslConjugateOrInverse b₁.deck d₀.deck := by
    rw [Subtype.ext hb₁,Subtype.ext hd₀]
    exact hdb
  have hHit : pairAxesMeet Δ₀.val (c : PSL2) (d : PSL2) := by
    rw [← hc₀,← hd₀,(pair_axes_meet_of_independent_classes a₁ b₁ c₀ d₀ hRelatedA hRelatedB),
      ha₁,hb₁,WP.V5.Local.FrameConjugacy.deckEquiv_val,WP.V5.Local.FrameConjugacy.deckEquiv_val]
    exact (pairAxesMeet_conjugacy g (a : PSL2) (b : PSL2) hg).mpr hp.1.2.2
  change ((Δ₀.val, (c : PSL2)), (d : PSL2)) ∈ nativeIntersectingClassPairs T ∧
    componentCoreFull Δ₀.val (exactAxisWords (Fin.cons (c : PSL2) (fun _ => (d : PSL2))))
  refine ⟨⟨hc,hd,hHit⟩,?_⟩
  have hAxA (i : Fin 2) : IsAxial (two_deck_axes (f a) (f b) i : PSL2) := by
    fin_cases i
    · exact ha₁ ▸ psl_axis_is_axial a₁
    · exact hb₁ ▸ psl_axis_is_axial b₁
  have hAxB (i : Fin 2) : IsAxial (two_deck_axes c d i : PSL2) := by
    fin_cases i
    · exact hc.2.1
    · exact hd.2.1
  have hRel (i : Fin 2) :
      pslConjugateOrInverse (two_deck_axes (f a) (f b) i) (two_deck_axes c d i) := by
    fin_cases i
    · exact hca
    · exact hdb
  have hClass := componentCoreFull_exactAxes_of_class Δ₀.val _ _ hAxA hAxB hRel
  rw [two_deck_axes_coe,two_deck_axes_coe] at hClass
  apply hClass.mpr
  have hConj := (componentCoreFull_exactAxes_conjugacy Γ₀.val Δ₀.val g hg
    (Fin.cons (a : PSL2) (fun _ => (b : PSL2)))).mpr hp.2
  have hAxes :
      (fun i : Fin 2 => g * (Fin.cons (a : PSL2) (fun _ => (b : PSL2)) : Fin 2 → PSL2) i * g⁻¹) =
        Fin.cons (f a : PSL2) (fun _ => (f b : PSL2)) := by
    funext i
    fin_cases i <;> rfl
  rwa [hAxes] at hConj

private def transport_full_core_pair (Γ₀ Δ₀ : CoreGroup) (g : PSL2)
    (hg : Γ₀.val.val.group.map (MulAut.conj g).toMonoidHom = Δ₀.val.val.group) (T : ℝ)
    (q : CanonicalFullCorePair Γ₀ T) : CanonicalFullCorePair Δ₀ T :=
  ⟨(transported_canonical_deck Γ₀.val Δ₀.val g hg q.val.1,
    transported_canonical_deck Γ₀.val Δ₀.val g hg q.val.2),
    transported_canonical_pair_mem Γ₀ Δ₀ g hg T q⟩

private theorem transported_canonical_deck_back (a : Deck Γ)
    (ha : canonicalDeckRepresentative Γ a) :
    let hBack := conjugate_deck_groups_symm Γ Δ C hC
    transported_canonical_deck Δ Γ C⁻¹ hBack (transported_canonical_deck Γ Δ C hC a) = a := by
  let hBack := conjugate_deck_groups_symm Γ Δ C hC
  let b := transported_canonical_deck Γ Δ C hC a
  let f := deckEquiv Δ Γ C⁻¹ hBack
  have hIdentity : f (e a) = a := by
    apply Subtype.ext
    change C⁻¹*(C*(a : PSL2)*C⁻¹)*(C⁻¹)⁻¹ = (a : PSL2)
    group
  have hMap := psl_class_transport f _ _ (transported_canonical_deck_spec Γ Δ C hC a).1
  rw [hIdentity] at hMap
  obtain ⟨hRev,hCanon⟩ := transported_canonical_deck_spec Δ Γ C⁻¹ hBack b
  exact canonicalDeckRepresentative_unique _ _
    (pslConjugate_symm (pslConjugate_trans hMap hRev)) hCanon ha

set_option maxHeartbeats 1800000 in
-- The two inverse identities unfold the dependent deck-group equivalences.
/-- Same original short core pair after a common PSL conjugation. Each
slot is recanonicalized independently and retains its period. -/
def canonicalFullCorePairEquiv (Γ₀ Δ₀ : CoreGroup) (g : PSL2)
    (hg : Γ₀.val.val.group.map (MulAut.conj g).toMonoidHom = Δ₀.val.val.group) (T : ℝ) :
    CanonicalFullCorePair Γ₀ T ≃ CanonicalFullCorePair Δ₀ T where
  toFun := transport_full_core_pair Γ₀ Δ₀ g hg T
  invFun := transport_full_core_pair Δ₀ Γ₀ g⁻¹ (conjugate_deck_groups_symm _ _ _ hg) T
  left_inv q := by
    apply Subtype.ext
    exact Prod.ext (transported_canonical_deck_back _ _ _ hg _ q.property.1.1.2.2.2.1)
      (transported_canonical_deck_back _ _ _ hg _ q.property.1.2.1.2.2.2.1)
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp only [transport_full_core_pair]
      simpa only [inv_inv] using transported_canonical_deck_back Δ₀.val Γ₀.val g⁻¹
        (conjugate_deck_groups_symm _ _ _ hg) _ q.property.1.1.2.2.2.1
    · dsimp only [transport_full_core_pair]
      simpa only [inv_inv] using transported_canonical_deck_back Δ₀.val Γ₀.val g⁻¹
        (conjugate_deck_groups_symm _ _ _ hg) _ q.property.1.2.1.2.2.2.1

theorem canonicalFullCorePairEquiv_lengths (Γ₀ Δ₀ : CoreGroup) (g : PSL2)
    (hg : Γ₀.val.val.group.map (MulAut.conj g).toMonoidHom = Δ₀.val.val.group) (T : ℝ)
    (q : CanonicalFullCorePair Γ₀ T) :
    let q' := canonicalFullCorePairEquiv Γ₀ Δ₀ g hg T q
    (pslWaistLength (q'.val.1 : PSL2), pslWaistLength (q'.val.2 : PSL2)) =
      (pslWaistLength (q.val.1 : PSL2), pslWaistLength (q.val.2 : PSL2)) :=
  Prod.ext
    (transported_canonical_deck_short Γ₀.val Δ₀.val g hg q.val.1 q.property.1.1).2
    (transported_canonical_deck_short Γ₀.val Δ₀.val g hg q.val.2 q.property.1.2.1).2

end WP.V5.NSSecond
