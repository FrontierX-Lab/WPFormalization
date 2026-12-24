import Papers.WP.Proof.Tight.JointCuspOrbit
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceChamberMarkedWords
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberJointReadout
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowReferenceWords
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceTripleAssembly
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceLabelledMeridians
/-! An actual pants vertex gives a relation of peripheral words before
abelianization. Filling the distinguished cusp identifies the cut cuff
with the inherited end in the unoriented quotient. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.PantsCollapse

open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.BorderedWP.TraceCoordinates

lemma ordered_three {α : Type*} [Fintype α] (h : Fintype.card α = 3)
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : α ≃ Fin 3, e a = 0 ∧ e b = 1 ∧ e c = 2 := by
  let f : Fin 3 → α := ![a, b, c]
  have hi : Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, by simp [h]⟩)
  exact ⟨e.symm, e.symm_apply_apply 0, e.symm_apply_apply 1, e.symm_apply_apply 2⟩

variable {Γ Δ : SurfaceGroup}

def PantsWords (a b c : Deck Γ) : Prop :=
  ∃ x y z : Deck Γ, x * y * z = 1 ∧ pslConjugateOrInverse a x ∧
    pslConjugateOrInverse b y ∧ pslConjugateOrInverse c z

lemma signed_map (f : Deck Γ →* Deck Δ) {a b : Deck Γ} (h : pslConjugateOrInverse a b) :
    pslConjugateOrInverse (f a) (f b) := by
  obtain ⟨r, hr | hr⟩ := h
  · exact ⟨f r, Or.inl (by rw [hr, map_mul, map_mul, map_inv])⟩
  · exact ⟨f r, Or.inr (by rw [hr, map_mul, map_mul, map_inv, map_inv])⟩

lemma signed_words {S : CofiniteSurfaceGroup} (P : PeripheralSystem S.val 3)
    (E : ReferencePants S P 0) (f : Deck S.val →* Deck Γ) {a b c : Deck Γ}
    (ha : pslConjugateOrInverse a (f (P.generator 0)))
    (hb : pslConjugateOrInverse b (f (P.generator 1)))
    (hc : pslConjugateOrInverse c (f (P.generator 2))) : PantsWords a b c := by
  obtain ⟨F, i, j, hij, hi, hj⟩ := reference_labelled_meridians S P E
  obtain ⟨x, _, hx, h, _⟩ := reference_triple_from_labelled_meridians S P F i j hij hi hj
  have he (i : Fin 3) : pslConjugateOrInverse (P.generator i) (x i) := h i
  exact ⟨f (x 0), f (x 1), f (x 2), by rw [← map_mul, ← map_mul, hx, map_one],
    pslConjugate_trans ha (signed_map f (he 0)), pslConjugate_trans hb (signed_map f (he 1)),
    pslConjugate_trans hc (signed_map f (he 2))⟩

open Protected
variable {p : ℕ} {R : CofiniteSurfaceGroup}

lemma collapse (P : PeripheralSystem R.val (p + 1)) (i : Fin p) (c : Deck R.val)
    (h : PantsWords (P.generator i.castSucc) (P.generator (Fin.last p)) c) :
    cappedWord (p := p) (k := 1) P (referenceUnorientedWord c) =
      cappedWord (p := p) (k := 1) P (boundary P i.castSucc).val := by
  obtain ⟨x, y, z, he, hx, hy, hz⟩ := h
  let N := Subgroup.normalClosure (range fun j : Fin 1 => P.generator (Fin.natAdd p j))
  have hb : P.generator (Fin.last p) ∈ N := by
    apply Subgroup.subset_normalClosure
    exact ⟨0, congrArg P.generator (by ext; simp)⟩
  have hy' : y ∈ N := by
    obtain ⟨d, hd | hd⟩ := hy
    · rw [hd]
      exact Subgroup.Normal.conj_mem inferInstance _ hb d
    · rw [hd]
      exact Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem hb) d
  have hzc : z = (x * y)⁻¹ := eq_inv_of_mul_eq_one_right he
  let pr := Quot.mk (fillRelation (p := p) (k := 1) P)
  calc
    pr c = pr z := Quot.sound (Or.inl hz)
    _ = pr (x * y) := Quot.sound (Or.inl ⟨1, Or.inr (by rw [hzc]; group)⟩)
    _ = pr x :=
      Quot.sound (Or.inr (Subgroup.Normal.conj_mem (show N.Normal from inferInstance) _ hy' x))
    _ = pr (P.generator i.castSucc) := Quot.sound (Or.inl (pslConjugate_symm hx))

section Chamber
open FiniteCut.GlobalFactory
variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn
    (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (P₀ : PeripheralSystem R.val n)

local notation "β" => peripheralCuspClassEquiv R.val l P₀
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "v[" c "]" => (componentEquiv l.group κ hi hs hd hf β).symm c
local notation "z[" c "]" => GlobalFactory.lift l.group F (v[c])
local notation "hz[" c "]" => GlobalFactory.lift_mem l.group F (v[c])
local notation "Γ[" c "]" => cutSurface R.val l F (z[c])
local notation "m[" c "]" => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "hSub[" c "]" => original_finite_cut_deck_inclusion R l F (z[c]) (Γ[c]) (m[c]) rfl
local notation "E[" c "]" => originalPieceCuspWallOrder D c
local notation "ce[" c "]" => (Fintype.equivFin {j : Fin n // (D).cuspVertex j = c}).symm
local notation "be[" c "]" => (Fintype.equivFin {j : Fin r × Fin 2 // (D).edgeVertex j = c}).symm
local notation "Q[" c "]" => orderedNativeMixedCusps R l κ hi hs hd hf β c (ce[c])
local notation "B[" c "]" => orderedNativeMixedBoundary R l κ hi hs hd hf β c (be[c])

set_option maxHeartbeats 1300000 in
-- The two inherited cusp indices and the incident edge share the
-- reindexing of the same actual marked chamber.
theorem chamber_words (c : Fin (D).components) (hc : (D).genus c = 0)
    (hn : (D).boundaryCount c = 3) (a b : Fin n) (hab : a ≠ b)
    (ha : (D).cuspVertex a = c) (hb : (D).cuspVertex b = c)
    (s : Fin r × Fin 2) (hs' : (D).edgeVertex s = c) :
    PantsWords (P₀.generator a) (P₀.generator b)
      (nativeReferencePSLAxis R.val l (κ s.1)).deck := by
  let A : {j : Fin n // (D).cuspVertex j = c} := ⟨a, ha⟩
  let B₀ : {j : Fin n // (D).cuspVertex j = c} := ⟨b, hb⟩
  let H : {j : Fin r × Fin 2 // (D).edgeVertex j = c} := ⟨s, hs'⟩
  let u := Fintype.equivFin ((D).Boundary c)
  obtain ⟨e, ea, eb, es⟩ := ordered_three (α := Fin ((D).boundaryCount c))
    (by rw [Fintype.card_fin, hn]) (u (Sum.inl A)) (u (Sum.inl B₀)) (u (Sum.inr H))
    (fun he => hab (congrArg Subtype.val (Sum.inl.inj (u.injective he))))
    (fun he => Sum.inl_ne_inr (u.injective he)) (fun he => Sum.inl_ne_inr (u.injective he))
  let st : Stable 0 3 := by decide
  let P := actualWPPeripheral 0 3 st
  let T := actualWPPants 0 3 st
  let e' := (E[c]).trans e
  let P' := reindexPeripheral P e'
  have hC := native_cofinite_pieceDomain_eq_core R l κ hs hd (z[c]) (hz[c])
  obtain ⟨M, _, _⟩ := original_finite_cut_chamber_restricts_to_actual_mixed_slice
    R l F (z[c]) (Γ[c]) (m[c]) rfl (hz[c]) P₀ (Q[c]) hf
    (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd) hC
    P' (B[c]) (WP.V5.CutComponentFamily.reindexReferencePants P e' T) hc
  let j := markedChamberDeckEmbedding M (hSub[c])
  have h₀ := original_reference_marked_chamber_cusp_word_reindex R l κ hi hs hd hf P₀ c e P M A
  have h₁ :=
    original_reference_marked_chamber_cusp_word_reindex R l κ hi hs hd hf P₀ c e P M B₀
  have h₂ :=
    original_reference_marked_chamber_boundary_word_reindex R l κ hi hs hd hf P₀ c e P M H
  dsimp only [u] at ea eb es
  rw [ea] at h₀
  rw [eb] at h₁
  rw [es] at h₂
  exact signed_words P T j h₀ h₁ h₂

end Chamber

section Orbit
variable (g : ℕ) (i : Fin p)
  (P : PeripheralSystem R.val (p + 1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (T : ReferencePants R P g) (j : Fin 1 ↪ Fin (Statements.pantsDimension g (p + 1)))

local notation "F" => actualReferencePantsCut R l P T
local notation "κ" => (F).classes ∘ j
local notation "hi" => (F).injective.comp j.injective
local notation "hs" => fun a => (F).simple (j a)
local notation "hd" => fun a b h => (F).disjoint (j a) (j b) (j.injective.ne h)
local notation "hf" => actual_reference_native_finite_area R l
local notation "β" => peripheralCuspClassEquiv R.val l P
local notation "D" => cutData l.group κ hi hs hd hf β

set_option maxHeartbeats 900000 in
-- One edge may be read from either side of its pair of pants.
theorem orbit_words (h : Nonempty ((D).Isomorphism (CuspOrbit.cut g i))) :
    PantsWords (P.generator i.castSucc) (P.generator (Fin.last p)) (T.axis (j 0)).deck := by
  obtain ⟨e⟩ := h
  let c := e.vertexEquiv.symm 0
  have h0 : e.vertexEquiv c = 0 := e.vertexEquiv.apply_symm_apply _
  have hg : (D).genus c = 0 := by rw [← e.genus_eq, h0]; rfl
  have hn : (D).boundaryCount c = 3 := by
    rw [e.boundaryCount_eq, h0, CuspOrbit.pants_count]
  have ha : (D).cuspVertex i.castSucc = c := by
    apply e.vertexEquiv.injective
    rw [e.cusp_eq, h0]
    simp [CuspOrbit.cut]
  have hb : (D).cuspVertex (Fin.last p) = c := by
    apply e.vertexEquiv.injective
    rw [e.cusp_eq, h0]
    simp [CuspOrbit.cut]
  let k : Fin 2 := if e.flip 0 then 1 else 0
  have he : (D).edgeVertex (0, k) = c := by
    apply e.vertexEquiv.injective
    rw [e.edge_eq, h0]
    cases ht : e.flip 0 <;> simp [CuspOrbit.cut, k, ht]
  have hw := chamber_words R l κ hi hs hd hf P c hg hn i.castSucc (Fin.last p)
    (Fin.castSucc_ne_last i) ha hb (0, k) he
  have hp : pslConjugateOrInverse
      (nativeReferencePSLAxis R.val l ((κ) 0)).deck (T.axis (j 0)).deck := by
    have hq := original_referenceWordClass_native_axis R.val l (T.axis (j 0))
    have hk := congrFun (original_adapted_prescribed_native_tuple R l P T j) 0
    rw [← hk]
    exact Quotient.exact hq
  obtain ⟨x, y, z, hp', hx, hy, hz⟩ := hw
  exact ⟨x, y, z, hp', hx, hy, pslConjugate_trans (pslConjugate_symm hp) hz⟩

end Orbit

lemma transported (P : PeripheralSystem R.val (p + 1)) (i : Fin p)
    (a : Deck R.val) (h : PantsWords (P.generator i.castSucc) (P.generator (Fin.last p)) a)
    (M : GeometricMarkingGroup P) (u : M.geometricAut) :
    PantsWords (P.generator i.castSucc) (P.generator (Fin.last p)) (u.val a) := by
  have hp (b : Fin (p + 1)) :
      pslConjugateOrInverse (P.generator b) (u.val (P.generator b)) := by
    obtain ⟨d, hd⟩ := ((M.geometric_mem u.val).mp u.property).1 b
    exact ⟨d, Or.inl hd⟩
  obtain ⟨x, y, z, hw, hx, hy, hz⟩ := h
  exact ⟨u.val x, u.val y, u.val z, by rw [← map_mul, ← map_mul, hw, map_one],
    pslConjugate_trans (hp _) (pslConjugateOrInverse_map u.val hx),
    pslConjugate_trans (hp _) (pslConjugateOrInverse_map u.val hy),
    pslConjugateOrInverse_map u.val hz⟩

theorem every_word_capped (P : PeripheralSystem R.val (p + 1)) (i : Fin p)
    (a : Deck R.val) (h : PantsWords (P.generator i.castSucc) (P.generator (Fin.last p)) a)
    (M : GeometricMarkingGroup P) (w : ReferenceWordOrbit M a) :
    cappedWord (p := p) (k := 1) P w.val =
      cappedWord (p := p) (k := 1) P (boundary P i.castSucc).val := by
  obtain ⟨u, hu⟩ := w.property
  rw [← hu]
  exact collapse P i (u.val a) (transported P i a h M u)

open WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)

lemma geometric_axial {n : ℕ} (P : PeripheralSystem R.val n)
    (M : GeometricMarkingGroup P) (u : M.geometricAut) (a : PSLAxis R.val) :
    IsAxial (u.val a.deck : PSL2) := by
  have h : IsAxial (a.deck : PSL2) :=
    ⟨a.axis, a.isometry, a.period, a.period_pos, a.translates⟩
  have hn : (u.val a.deck : PSL2) ≠ 1 := by
    intro he
    have hu : u.val a.deck = u.val 1 := by rw [map_one]; exact Subtype.ext he
    exact axial_ne_one h (congrArg Subtype.val (u.val.injective hu))
  by_contra hno
  have hp := (parabolic_iff_not_axial_of_deck R.val _ (u.val a.deck).property hn).mpr hno
  obtain ⟨i, d, k, hk, hd⟩ := (P.complete _).mp hp
  obtain ⟨r, hr⟩ := ((M.geometric_mem u.val).mp u.property).1 i
  apply parabolic_not_axial _ h
  apply (P.complete a.deck).mpr
  refine ⟨i, u.val.symm (d * r⁻¹), k, hk, ?_⟩
  apply u.val.injective
  rw [map_mul, map_mul, map_zpow, map_inv, MulEquiv.apply_symm_apply, hr, hd,
    conj_zpow]
  group

lemma axis_not_boundary {n : ℕ} (P : PeripheralSystem R.val n) (a : PSLAxis R.val)
    (j : Fin n) : referenceUnorientedWord (P.generator j) ≠ referenceUnorientedWord a.deck := by
  intro h
  have he := pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact h)
  have ha : IsAxial (a.deck : PSL2) :=
    ⟨a.axis, a.isometry, a.period, a.period_pos, a.translates⟩
  apply parabolic_not_axial _ ha
  apply (P.complete a.deck).mpr
  obtain ⟨d, hd | hd⟩ := he
  · exact ⟨j, d, 1, by decide, by rw [zpow_one, hd]⟩
  · exact ⟨j, d, -1, by decide, by rw [zpow_neg_one, hd]⟩

lemma every_word_interior {n : ℕ} (P : PeripheralSystem R.val n) (M : GeometricMarkingGroup P)
    (a : PSLAxis R.val) (ha : InjOn (fun t => Representation.projection R.val (a.axis t))
      (Ico 0 a.period)) (w : ReferenceWordOrbit M a.deck) :
    ∃ c : Cycle P, c.val = w.val ∧ ¬ ∃ j, boundary P j = c := by
  obtain ⟨u, hu⟩ := w.property
  obtain ⟨_, F, _, hF⟩ := (M.geometric_mem u.val).mp u.property
  let A := fun _ : Fin 1 => a
  have hs : IsSimpleCut R.val A :=
    ⟨fun _ => ha, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  obtain ⟨b, hb, hs'⟩ := exists_geometrically_transported_simple_axes R.val R.val A hs
    u.val F hF (fun _ => geometric_axial P M u a)
  have he : referenceUnorientedWord (b 0).deck = w.val := by rw [hb]; exact hu
  let c : Cycle P := ⟨w.val, Or.inr ⟨b 0, he, hs'.1 0⟩⟩
  refine ⟨c, rfl, ?_⟩
  rintro ⟨j, hj⟩
  exact axis_not_boundary P (b 0) j ((congrArg Subtype.val hj).trans he.symm)

lemma test_zero (P : PeripheralSystem R.val (p + 1)) (i : Fin p)
    (a : PSLAxis R.val) (ha : InjOn (fun t => Representation.projection R.val (a.axis t))
      (Ico 0 a.period))
    (h : PantsWords (P.generator i.castSucc) (P.generator (Fin.last p)) a.deck)
    (M : GeometricMarkingGroup P) (L : Fin p → ℝ)
    (x : BorderedWP.MarkedClass P (Fin.append L (fun _ : Fin 1 => 0)))
    (hx : ∀ c : Cycle P, cappedWord (p := p) (k := 1) P c.val =
      cappedWord (p := p) (k := 1) P (boundary P i.castSucc).val →
        cycleLength x c ≤ L i → c = boundary P i.castSucc) :
    referenceOrbitLengthTest M a.deck (CuspOrbit.test i L)
      (BorderedWP.forgetMarking P _ x) = 0 := by
  obtain ⟨ρ, hr⟩ := Quot.exists_rep x
  have hex : BorderedWP.toMarkedClass ρ = x := hr
  rw [← hex] at hx ⊢
  change referenceOrbitLengthTest M a.deck (CuspOrbit.test i L) (BorderedWP.toModuli ρ) = _
  rw [referenceOrbitLengthTest_toModuli]
  apply ENNReal.tsum_eq_zero.mpr
  intro w
  obtain ⟨c, hc, hn⟩ := every_word_interior P M a ha w
  have he := every_word_capped P i a.deck h M w
  rw [← hc] at he ⊢
  rw [← cycleLength_interior ρ c hn]
  have hlt : L i < cycleLength (BorderedWP.toMarkedClass ρ) c :=
    lt_of_not_ge (fun h' => hn ⟨i.castSucc, (hx c he h').symm⟩)
  exact Set.indicator_of_notMem (not_le_of_gt hlt : cycleLength (BorderedWP.toMarkedClass ρ) c ∉
    Iic (L i)) (fun _ => (1 : ℝ≥0∞))

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments CuspOrbit WP.V5.Stage1.CoherentLift
local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

theorem reads_zero (g : ℕ) (hs : Stable g p) (i : Fin p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j)
    (Slices : ClassicalBorderedSlices W₀)
    (he : ∀ g n (st : Stable g n) A hA, (Slices.typeSource g n st).toOriginal A hA =
      (actualWPStableModuliEquiv g n A st hA).symm)
    (f : actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)) → ℝ≥0∞)
    (hf : ReadsOrbit g i W₀ Slices hs L hL f)
    (X : actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)))
    (hX : X ∈ jointTightRegions.region g p 1 L (fun _ => 0)) : f X = 0 := by
  let A := Fin.append L (fun _ : Fin 1 => 0)
  let hg := with_cusp_stable g hs
  let hA := CuspOrbit.extended_nonneg L hL
  let P := actualWPPeripheral g (p + 1) hg
  let M := ((W₀).typeData g (p + 1) hg).markingGroup
  let x := marking g (p + 1) A X
  have hx : BorderedWP.forgetMarking P A x = actualWPStableModuliEquiv g (p + 1) A hg hA X :=
    (exists_marking g (p + 1) hg A hA).choose_spec.2 X
  obtain ⟨T, j, hc, rfl⟩ := hf
  rw [comp_apply, he, MeasurableEquiv.symm_symm]
  let R := ((W₀).typeData g (p + 1) hg).reference
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  refine (congrArg (referenceOrbitLengthTest M (T.axis (j 0)).deck (CuspOrbit.test i L))
    hx.symm).trans ?_
  exact test_zero P i (T.axis (j 0)) (T.simple (j 0))
    (orbit_words g i P l T j hc) M L x (hX i)

open CuspDefect

lemma all_admissible (g n : ℕ) (A : Fin n → ℝ) : admissible g n A n = univ := by
  apply eq_univ_of_forall
  intro X
  let P := actualWPPeripheral g n (wpSlice_admissible X).1
  intro i _ c he _
  exact Subtype.ext (cappedWord_injective (p := n) P
    ((projection_eq_capped (p := n) (k := 0) P _ _).mp he))

lemma obstruction_eq (g : ℕ) (L : Fin p → ℝ)
    (hr : jointTightRegions.region g p 1 L (fun _ => 0) =
      admissible g (p + 1) (Fin.append L (fun _ : Fin 1 => 0)) p) :
    obstruction g (p + 1) (Fin.append L (fun _ : Fin 1 => 0)) p =
      (jointTightRegions.region g p 1 L (fun _ => 0))ᶜ := by
  rw [obstruction, all_admissible, hr]
  ext X
  exact ⟨fun h => h.2, fun h => ⟨mem_univ X, h⟩⟩

def OnFailures (g : ℕ) (L : Fin p → ℝ)
    (f : Fin p → actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)) → ℝ≥0∞) : Prop :=
  ∀ᵐ X ∂actualWPModuliMeasure g (p + 1) (Fin.append L (fun _ => 0)),
    X ∈ obstruction g (p + 1) (Fin.append L (fun _ => 0)) p → ∑ i, f i X = 1

lemma on_failures_iff (g : ℕ) (L : Fin p → ℝ)
    (f : Fin p → actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)) → ℝ≥0∞)
    (hz : ∀ X, X ∉ obstruction g (p + 1) (Fin.append L (fun _ => 0)) p → ∀ i, f i X = 0) :
    OnFailures g L f ↔ CountRule g L f := by
  constructor
  · intro h
    filter_upwards [h] with X hX
    by_cases hx : X ∈ obstruction g (p + 1) (Fin.append L (fun _ => 0)) p
    · rw [indicator_of_mem hx]
      exact hX hx
    · rw [indicator_of_notMem hx]
      exact Finset.sum_eq_zero (fun i _ => hz X hx i)
  · intro h
    filter_upwards [h] with X hX hx
    rw [hX, indicator_of_mem hx]

open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

/-- On the original WP family the unfolded masses come entirely from failures of
tightness. Only counting *on* this failure set is left to identify the mass. -/
theorem joint_supported_orbits (g : ℕ) (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j) :
    ∃ f : Fin p → actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)) → ℝ≥0∞,
      JointFamily g hs L hL f ∧ (∀ i, Measurable (f i)) ∧
      (∀ i, (∫⁻ X, f i X ∂actualWPModuliMeasure g (p + 1) (Fin.append L (fun _ => 0))) =
        ENNReal.ofReal (CuspOrbit.kernel g i jointTheory L)) ∧
      (∀ X, X ∈ jointTightRegions.region g p 1 L (fun _ => 0) → ∀ i, f i X = 0) ∧
      (OnFailures g L f → ObstructionIntegral g p 0 L) := by
  obtain ⟨Slices, hS⟩ := exists_actual_canonical_positive_WP_bordered_slices
    jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
  have h : ∀ i : Fin p, ∃ f : actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)) → ℝ≥0∞,
      ReadsOrbit g i W₀ Slices hs L hL f ∧ Measurable f ∧
      (∫⁻ X, f X ∂actualWPModuliMeasure g (p + 1) (Fin.append L (fun _ => 0))) =
        ENNReal.ofReal (CuspOrbit.kernel g i jointTheory L) := by
    intro i
    let hg := with_cusp_stable g hs
    let R := ((W₀).typeData g (p + 1) hg).reference
    let l := classicalLift (Deck R.val) R.val.property.2
    let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
    let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
    let A := Fin.append L (fun _ : Fin 1 => 0)
    let b : LengthFace (p + 1) {j | A j = 0} :=
      ⟨A, fun j => ⟨fun h => h, fun h => lt_of_le_of_ne (extended_nonneg L hL j) (Ne.symm h)⟩⟩
    exact orbit_of_fibre g i W₀ Slices hs L hL b rfl l rfl
      (exists_positive_singleton_orbit_integral W₀ Slices (CuspOrbit.cut g i)
        (CuspOrbit.stable g i hs) hg
        (CuspOrbit.connected g i) (CuspOrbit.euler g i) l b)
  choose f hf hm hu using h
  have hz : ∀ X, X ∈ jointTightRegions.region g p 1 L (fun _ => 0) → ∀ i, f i X = 0 :=
    fun X hX i => reads_zero g hs i L hL Slices (fun a b h A hA => (hS a b h A hA).2)
      (f i) (hf i) X hX
  refine ⟨f, ⟨Slices, hf⟩, hm, hu, hz, fun hc => integral_of_counts g hs L hL f hm hu
    ((on_failures_iff g L f ?_).mp hc)⟩
  intro X hX
  rw [obstruction_eq g L (region_eq hs L 1), mem_compl_iff, not_not] at hX
  exact hz X hX

end WP.V5.GenuineChildCut.PantsCollapse

end
