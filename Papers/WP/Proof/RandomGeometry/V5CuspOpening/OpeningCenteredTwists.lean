import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginSampledCuspedFN
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.TwistOriginMeasure

/-! Physical trace coordinates in a mixed fixed-length slice.
The marked volume is independent of the continuous choice of zero twist.
We use the same transverse reference words as on the original cusped surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Topology
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.Statements WP.V5.Local.BorderedSource
open WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_inv)
open WP.V5.RootedHolonomy.PositiveFrame (project)

namespace WP.V5.Brownian.BC.OpeningHead

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g} {L₀ : Fin n → ℝ}

private theorem opening_mixed_full_axis_signed_translation {R : CofiniteSurfaceGroup}
    (ρ : Representation R) (a : Deck R.val) (Q : SL(2, ℝ))
    (hQ : NormalizesImageAxis ρ a Q) (forward : Bool) :
    let L := physicalLength (ρ.hom a)
    physicalAxisTranslation Q (if forward then L else -L) = ρ.hom (if forward then a else a⁻¹) := by
  intro L
  cases forward
  · simp only [Bool.false_eq_true,ite_false,map_inv]
    rw [hQ.2]
    change project (Q * diagonal (-L) * Q⁻¹) = (project (Q * diagonal L * Q⁻¹))⁻¹
    rw [←map_inv,←diagonal_inv]
    congr 1
    group
  · simpa only [ite_true] using hQ.2.symm

private theorem opening_mixed_wall_commutes_with_cuff {R : CofiniteSurfaceGroup}
    {A : PSLAxis R.val} (S : CutSides A) (d : wallStabilizer A) : Commute A.deck d.val := by
  have hd : d.val ∈ Subgroup.zpowers A.deck := S.edgeCyclic ▸ d.property
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp hd
  rw [←hm]
  exact (Commute.refl A.deck).zpow_right m

private theorem opening_mixed_full_cuff_side_hom {R : CofiniteSurfaceGroup} {n g : ℕ}
    {P : PeripheralSystem R.val n} {L₀ : Fin n → ℝ}
    (D : ReferencePants R P g) (j : Fin (pantsDimension g n))
    (forward : Bool) :
    ∃ T : Deck R.val →* Deck R.val, ∀ (ρ σ : BorderedWP.MarkedRepresentation P L₀),
      let L := physicalLength (ρ.val.hom (D.axis j).deck)
      BorderedWP.PhysicalTwistRelation D j ρ σ (if forward then L else -L) →
      σ.val.hom = ρ.val.hom.comp T := by
  let A := D.axis j
  let S := D.sides j
  let a := A.deck
  let c := if forward then a else a⁻¹
  have hComm (d : wallStabilizer A) : Commute c d.val := by
    cases forward
    · exact (opening_mixed_wall_commutes_with_cuff S d).inv_left
    · exact opening_mixed_wall_commutes_with_cuff S d
  rcases D.presentation j with hSep | ⟨U,hNonsep⟩
  · let f := (componentStabilizer A S.left).subtype
    let h := (MulAut.conj c).toMonoidHom.comp (componentStabilizer A S.right).subtype
    have hCompat (d : wallStabilizer A) : f (edgeToLeft S d) = h (edgeToRight S d) := by
      change d.val = c*d.val*c⁻¹
      rw [(hComm d).eq,mul_inv_cancel_right]
    obtain ⟨T,hT,_⟩ := hSep.2 (Deck R.val) f h hCompat
    refine ⟨T,fun ρ σ => ?_⟩
    intro L hTw
    let t := if forward then L else -L
    obtain ⟨Q,hQ | hQ⟩ := hTw
    · have hActual : SeparatingTwistRelation S ρ.val σ.val Q t := hQ.2
      have hShift : physicalAxisTranslation Q t = ρ.val.hom c :=
        opening_mixed_full_axis_signed_translation ρ.val a Q hActual.1 forward
      let l := ρ.val.hom.comp f
      let r := ρ.val.hom.comp h
      have hAt (d : wallStabilizer A) : l (edgeToLeft S d) = r (edgeToRight S d) :=
        congrArg ρ.val.hom (hCompat d)
      have hUnique := hSep.2 PSL2 l r hAt
      apply hUnique.unique
      · refine ⟨hActual.2.1,?_⟩
        intro v
        change σ.val.hom v.val = ρ.val.hom (c*v.val*c⁻¹)
        rw [hActual.2.2 v,hShift,map_mul,map_mul,map_inv]
      · constructor
        · intro v
          change ρ.val.hom (T v.val) = ρ.val.hom (f v)
          rw [hT.1 v]
        · intro v
          change ρ.val.hom (T v.val) = ρ.val.hom (h v)
          rw [hT.2 v]
    · obtain ⟨U,_,_⟩ := hQ
      exact (hSep.1 U.stableLetter U.sideImage).elim
  · let f := (componentStabilizer A S.left).subtype
    let b := c*U.stableLetter
    have hCompat (d : wallStabilizer A) :
        b⁻¹ * f (edgeToLeft S d) * b = f (edgeConjugateLeft U d) := by
      change (c*U.stableLetter)⁻¹*d.val*(c*U.stableLetter) = U.stableLetter⁻¹*d.val*U.stableLetter
      calc
        _ = U.stableLetter⁻¹*(c⁻¹*d.val*c)*U.stableLetter := by group
        _ = _ := by rw [(hComm d).inv_left.eq,mul_assoc d.val,inv_mul_cancel,mul_one]
    obtain ⟨T,hT,_⟩ := hNonsep (Deck R.val) f b hCompat
    refine ⟨T,fun ρ σ => ?_⟩
    intro L hTw
    let t := if forward then L else -L
    obtain ⟨Q,hQ | hQ⟩ := hTw
    · exact (hQ.1.1 U.stableLetter U.sideImage).elim
    · obtain ⟨V,_,hV⟩ := hQ
      have hActual : NonseparatingTwistRelation U ρ.val σ.val Q t :=
        nonseparatingTwistRelation_change_stableLetter V U ρ.val σ.val Q t hV
      have hShift : physicalAxisTranslation Q t = ρ.val.hom c :=
        opening_mixed_full_axis_signed_translation ρ.val a Q hActual.1 forward
      let l := ρ.val.hom.comp f
      let b' := ρ.val.hom b
      have hAt (d : wallStabilizer A) :
          b'⁻¹ * l (edgeToLeft S d) * b' = l (edgeConjugateLeft U d) := by
        simpa only [b',l,MonoidHom.comp_apply,map_mul,map_inv] using congrArg ρ.val.hom (hCompat d)
      have hUnique := hNonsep PSL2 l b' hAt
      apply hUnique.unique
      · refine ⟨?_,hActual.2.1⟩
        rw [hActual.2.2,hShift]
        exact (map_mul ρ.val.hom c U.stableLetter).symm
      · constructor
        · change ρ.val.hom (T U.stableLetter) = ρ.val.hom b
          rw [hT.1]
        · intro v
          change ρ.val.hom (T v.val) = ρ.val.hom (f v)
          rw [hT.2 v]

/-- For every original cuff and each direction, one fixed original deck
substitution reads the whole physical twist on every marked holonomy. -/
private theorem opening_mixed_reference_full_cuff_deck_homs {R : CofiniteSurfaceGroup} {n g : ℕ}
    {P : PeripheralSystem R.val n} {L₀ : Fin n → ℝ}
    (D : ReferencePants R P g) :
    ∃ T : Fin (pantsDimension g n) → Bool → (Deck R.val →* Deck R.val),
      ∀ (j : Fin (pantsDimension g n)) (forward : Bool)
        (ρ σ : BorderedWP.MarkedRepresentation P L₀),
        let L := physicalLength (ρ.val.hom (D.axis j).deck)
        BorderedWP.PhysicalTwistRelation D j ρ σ (if forward then L else -L) →
        σ.val.hom = ρ.val.hom.comp (T j forward) := by
  choose T hT using opening_mixed_full_cuff_side_hom (L₀:=L₀) D
  exact ⟨T,hT⟩

/-- The physical twist on the given mixed slice. -/
private def openingPhysicalTwist (F : BorderedWP.ClassicalFNCoordinates D L₀)
    (i : Fin (pantsDimension g n))
    (x : BorderedWP.MarkedClass P L₀) (t : ℝ) : BorderedWP.MarkedClass P L₀ :=
  F.chart.symm (borderedFNTwistCoordinate i (F.chart x) t)

/-- The coordinate action is the one fixed by the actual physical relation
on mixed marked representations. -/
private theorem opening_mixed_physical_twist_eq_of_relation
    (F : BorderedWP.ClassicalFNCoordinates D L₀)
    (i : Fin (pantsDimension g n)) (ρ σ : BorderedWP.MarkedRepresentation P L₀) (t : ℝ)
    (hRel : BorderedWP.PhysicalTwistRelation D i ρ σ t) :
    openingPhysicalTwist F i (BorderedWP.toMarkedClass ρ) t = BorderedWP.toMarkedClass σ := by
  apply F.chart.injective
  rw [openingPhysicalTwist,F.chart.apply_symm_apply]
  exact (Subtype.ext (F.actualTwist ρ σ i t hRel)).symm

/-- The physical actions on the mixed marked surfaces are jointly continuous. -/
private theorem opening_mixed_physical_twist_continuous (F : BorderedWP.ClassicalFNCoordinates D L₀)
    (i : Fin (pantsDimension g n)) :
    Continuous (fun p : BorderedWP.MarkedClass P L₀ × ℝ => openingPhysicalTwist F i p.1 p.2) := by
  apply F.chart.symm.continuous.comp
  apply Continuous.subtype_mk
  change Continuous (fun p : BorderedWP.MarkedClass P L₀ × ℝ => ((F.chart p.1).val.1,
    fun j => (F.chart p.1).val.2 j + if j = i then p.2 else 0))
  apply ((continuous_fst.comp continuous_subtype_val).comp
    (F.chart.continuous.comp continuous_fst)).prodMk
  apply continuous_pi
  intro j
  apply ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val) |>.comp
    (F.chart.continuous.comp continuous_fst)).add
  by_cases he : j = i
  · simpa only [ite_eq_left he] using
      (continuous_snd : Continuous (Prod.snd : BorderedWP.MarkedClass P L₀ × ℝ → ℝ))
  · simpa only [ite_eq_right he] using
      (continuous_const : Continuous (fun _ : BorderedWP.MarkedClass P L₀ × ℝ => (0 : ℝ)))

/-- All the actual cuff twists commute on the mixed marked moduli. -/
private theorem opening_mixed_physical_twists_commute (F : BorderedWP.ClassicalFNCoordinates D L₀)
    (i j : Fin (pantsDimension g n)) (x : BorderedWP.MarkedClass P L₀) (s t : ℝ) :
    openingPhysicalTwist F j (openingPhysicalTwist F i x s) t =
      openingPhysicalTwist F i (openingPhysicalTwist F j x t) s := by
  unfold openingPhysicalTwist
  simp only [F.chart.apply_symm_apply]
  congr 1
  apply Subtype.ext
  refine Prod.ext rfl (funext fun k => ?_)
  change (F.chart x).val.2 k + (if k = i then s else 0) + (if k = j then t else 0) =
    (F.chart x).val.2 k + (if k = j then t else 0) + (if k = i then s else 0)
  ring

private def mixedFace (hL : ∀ j, 0 ≤ L₀ j) : LengthFace n {j | L₀ j = 0} :=
  ⟨L₀,fun i => ⟨id,fun h => lt_of_le_of_ne (hL i) (Ne.symm h)⟩⟩

private def mixedWordLength (hL : ∀ j, 0 ≤ L₀ j)
    (d : Deck R.val) (x : BorderedWP.MarkedClass P L₀) : ℝ :=
  actual_totalMarkedWordLength P {j | L₀ j = 0} d (markedSlice P (mixedFace hL) x)

private theorem mixed_word_rep (hL : ∀ j, 0 ≤ L₀ j)
    (d : Deck R.val) (ρ : BorderedWP.MarkedRepresentation P L₀) :
    mixedWordLength hL d (BorderedWP.toMarkedClass ρ) = physicalLength (ρ.val.hom d) := rfl

private theorem opening_mixed_twist_add (C : BorderedWP.ClassicalFNCoordinates D L₀)
    (i : Fin (pantsDimension g n)) (x : BorderedWP.MarkedClass P L₀) (s t : ℝ) :
    openingPhysicalTwist C i (openingPhysicalTwist C i x s) t =
      openingPhysicalTwist C i x (s+t) := by
  unfold openingPhysicalTwist
  simp only [C.chart.apply_symm_apply]
  congr 1
  apply Subtype.ext
  refine Prod.ext rfl (funext fun j => ?_)
  change (C.chart x).val.2 j + (if j = i then s else 0) + (if j = i then t else 0) =
    (C.chart x).val.2 j + (if j = i then s+t else 0)
  split_ifs <;> ring

/-- Any fixed actual transverse words with strict physical centers and
spectator invariance have continuous covariant mixed center positions. -/
private theorem mixed_centres (hL₀ : ∀ j, 0 ≤ L₀ j) (C : BorderedWP.ClassicalFNCoordinates D L₀)
    (d : Fin (pantsDimension g n) → Deck R.val)
    (hSpectator : ∀ (i j : Fin (pantsDimension g n)), i ≠ j → ∀ {L : Fin n → ℝ}
      (ρ σ : BorderedWP.MarkedRepresentation P L) (t : ℝ),
      BorderedWP.PhysicalTwistRelation D j ρ σ t →
      physicalLength (σ.val.hom (d i)) = physicalLength (ρ.val.hom (d i)))
    (hActive : ∀ (i : Fin (pantsDimension g n)) {L : Fin n → ℝ}
      (ρ : BorderedWP.MarkedRepresentation P L) (σ : ℝ → BorderedWP.MarkedRepresentation P L),
      (∀ t, BorderedWP.PhysicalTwistRelation D i ρ (σ t) t) →
      ∃ c : ℝ, StrictAntiOn (fun t => physicalLength ((σ t).val.hom (d i))) (Iic c) ∧
        StrictMonoOn (fun t => physicalLength ((σ t).val.hom (d i))) (Ici c))
    (hAx : ∀ (i : Fin (pantsDimension g n)) {L : Fin n → ℝ}
      (ρ : BorderedWP.MarkedRepresentation P L), IsAxial (ρ.val.hom (d i))) :
    let I := Fin (pantsDimension g n)
    ∃ q : I → BorderedWP.MarkedClass P L₀ → ℝ,
      (∀ i, Continuous (q i)) ∧
      (∀ i j x t, q i (openingPhysicalTwist C j x t) = q i x - if i = j then t else 0) ∧
      ∀ i x,
        let f := fun t : ℝ => mixedWordLength hL₀ (d i) (openingPhysicalTwist C i x t)
        StrictAntiOn f (Iic (q i x)) ∧ StrictMonoOn f (Ici (q i x)) := by
  classical
  let I := Fin (pantsDimension g n)
  let length (i : I) := mixedWordLength hL₀ (d i) (P := P)
  let F (i : I) (p : BorderedWP.MarkedClass P L₀ × ℝ) := openingPhysicalTwist C i p.1 p.2
  have hL (i : I) : Continuous (length i) := by
    have h := continuous_actual_totalMarkedWordLength P {j | L₀ j = 0} (d i) fun ρ =>
      hAx i (⟨ρ.val.2,ρ.property⟩ : BorderedWP.MarkedRepresentation P ρ.val.1.val)
    exact h.comp (continuous_markedSlice P (mixedFace hL₀))
  have hPure (i j : I) (x : BorderedWP.MarkedClass P L₀) (t : ℝ) (hij : i ≠ j) :
      length i (F j (x,t)) = length i x := by
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
    obtain ⟨σ,hσ,_⟩ := C.physicalTwists ρ j t
    change length i (openingPhysicalTwist C j (BorderedWP.toMarkedClass ρ) t) =
      length i (BorderedWP.toMarkedClass ρ)
    rw [opening_mixed_physical_twist_eq_of_relation C j ρ σ t hσ]
    unfold length
    rw [mixed_word_rep,mixed_word_rep]
    exact hSpectator i j hij ρ σ t hσ
  have hCent (i : I) (x : BorderedWP.MarkedClass P L₀) : ∃ q : ℝ,
      StrictAntiOn (fun t => length i (F i (x,t))) (Iic q) ∧
        StrictMonoOn (fun t => length i (F i (x,t))) (Ici q) := by
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
    choose σ hσ using fun t : ℝ => (C.physicalTwists ρ i t).exists
    have hE (t : ℝ) :
        length i (F i (BorderedWP.toMarkedClass ρ,t)) = physicalLength ((σ t).val.hom (d i)) := by
      change length i (openingPhysicalTwist C i (BorderedWP.toMarkedClass ρ) t) = _
      rw [opening_mixed_physical_twist_eq_of_relation C i ρ (σ t) t (hσ t)]
      exact mixed_word_rep hL₀ (d i) (σ t)
    change ∃ q, StrictAntiOn (fun t => length i (F i (BorderedWP.toMarkedClass ρ,t))) (Iic q) ∧
      StrictMonoOn (fun t => length i (F i (BorderedWP.toMarkedClass ρ,t))) (Ici q)
    rw [funext hE]
    exact hActive i ρ σ hσ
  choose q hqL hqR using hCent
  have hMin (i : I) (x : BorderedWP.MarkedClass P L₀) (t : ℝ) :
      length i (F i (x,q i x)) ≤ length i (F i (x,t)) := by
    rcases le_or_gt t (q i x) with h | h
    · exact (hqL i x).antitoneOn h (mem_Iic.mpr le_rfl) h
    · exact (hqR i x).monotoneOn (mem_Ici.mpr le_rfl) h.le h.le
  refine ⟨q,fun i => continuous_of_strict_twist_centres
    (fun t => (hL i).comp ((opening_mixed_physical_twist_continuous C i).comp
      (continuous_id.prodMk continuous_const))) (hqL i) (hqR i),?_,fun i x => ⟨hqL i x,hqR i x⟩⟩
  intro i j x t
  change q i (F j (x,t)) = q i x - if i = j then t else 0
  have hU := is_unique_minimum_of_strict_twist_centre (hqL i (F j (x,t))) (hqR i (F j (x,t)))
  apply hU.unique (hMin i (F j (x,t)))
  intro s
  by_cases he : i = j
  · subst j
    simp only [ite_true,F,opening_mixed_twist_add,show t+(q i x-t)=q i x by ring]
    exact hMin i x (t+s)
  · rw [ite_eq_right he,sub_zero]
    have e₁ : F i (F j (x,t),q i x) = F j (F i (x,q i x),t) :=
      opening_mixed_physical_twists_commute C j i x t (q i x)
    have e₂ : F i (F j (x,t),s) = F j (F i (x,s),t) :=
      opening_mixed_physical_twists_commute C j i x t s
    rw [e₁,e₂,hPure i j _ _ he,hPure i j _ _ he]
    exact hMin i x s

/-- Translating the original physical twist origin by its continuous
covariant center preserves the exact marked FN measure. -/
private theorem mixed_coordinates (C : BorderedWP.ClassicalFNCoordinates D L₀)
    (q : Fin (pantsDimension g n) → BorderedWP.MarkedClass P L₀ → ℝ) (hq : ∀ i, Continuous (q i))
    (hCov : ∀ i j x t, q i (openingPhysicalTwist C j x t) = q i x - if i = j then t else 0) :
    ∃ F : BorderedWP.ClassicalFNCoordinates D L₀,
      BorderedWP.markedFNMeasure F = BorderedWP.markedFNMeasure C ∧
      ∀ x, (F.chart x).val = ((C.chart x).val.1,fun i => -q i x) := by
  let I := Fin (pantsDimension g n)
  let o (l : PositiveInternalCuffLengths g n) (i : I) :=
    q i (C.chart.symm (originalZeroTwistCoordinates l))
  have ho : Continuous o := continuous_pi fun i =>
    (hq i).comp (C.chart.symm.continuous.comp continuous_originalZeroTwistCoordinates)
  let F := C.withContinuousTwistOrigin o ho
  refine ⟨F,actual_bordered_markedFNMeasure_independent_twist_origin F C,?_⟩
  intro x
  refine Prod.ext rfl (funext fun i => ?_)
  have hA := original_twist_centre_full_coordinate_affine
    (fun p => q i (C.chart.symm p)) i (fun p j t => by
      simpa only [openingPhysicalTwist,C.chart.apply_symm_apply] using
        hCov i j (C.chart.symm p) t) (C.chart x)
  rw [C.chart.symm_apply_apply] at hA
  change q i x = o (positiveFNInternalLengths (C.chart x)) i - (C.chart x).val.2 i at hA
  change (C.chart x).val.2 i - o (positiveFNInternalLengths (C.chart x)) i = -q i x
  rw [hA,neg_sub]

private theorem opening_mixed_physical_twist_zero (C : BorderedWP.ClassicalFNCoordinates D L₀)
    (i : Fin (pantsDimension g n)) (x : BorderedWP.MarkedClass P L₀) :
    openingPhysicalTwist C i x 0 = x := by
  unfold openingPhysicalTwist
  conv_rhs => rw [←C.chart.symm_apply_apply x]
  congr 1
  apply Subtype.ext
  refine Prod.ext rfl (funext fun j => ?_)
  change (C.chart x).val.2 j + (if j = i then (0 : ℝ) else 0) = (C.chart x).val.2 j
  rw [ite_self,add_zero]

private theorem actual_origin_positive_profile_strict_centres (a b c r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hTrace : ∀ t : ℝ, 2 < a*Real.exp (r*t)+b*Real.exp (-(r*t))+c) :
    let f (t : ℝ) := 2*Real.arcosh ((a*Real.exp (r*t)+b*Real.exp (-(r*t))+c)/2)
    ∃ q, StrictAntiOn f (Iic q) ∧ StrictMonoOn f (Ici q) := by
  intro f
  let T (t : ℝ) := a*Real.exp t+b*Real.exp (-t)+c
  have hT (t : ℝ) : 2 < T t := by
    have ht := hTrace (t/r)
    have he : r*(t/r) = t := by field_simp
    rwa [he] at ht
  obtain ⟨q,hL,hR⟩ := abs_trace_two_exponentials_has_strict_centre a b c ha.ne' hb.ne'
    (fun t => (show 0 < T t by linarith only [hT t]).ne')
  have hComp (u v : ℝ) (h : |T (r*u)| < |T (r*v)|) : f u < f v := by
    rw [abs_of_pos (by linarith only [hT (r*u)]),abs_of_pos (by linarith only [hT (r*v)])] at h
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    exact (Real.arcosh_lt_arcosh (by linarith only [hT (r*u)])
      (by linarith only [hT (r*v)])).mpr (by linarith only [h])
  refine ⟨q/r,?_,?_⟩
  · intro u hu v hv huv
    have hU := (le_div_iff₀ hr).mp hu
    have hV := (le_div_iff₀ hr).mp hv
    apply hComp
    exact hL (show r*u ≤ q by rwa [mul_comm]) (show r*v ≤ q by rwa [mul_comm])
      (mul_lt_mul_of_pos_left huv hr)
  · intro u hu v hv huv
    have hU := (div_le_iff₀ hr).mp hu
    have hV := (div_le_iff₀ hr).mp hv
    apply hComp
    exact hR (show q ≤ r*u by rwa [mul_comm]) (show q ≤ r*v by rwa [mul_comm])
      (mul_lt_mul_of_pos_left huv hr)

set_option maxHeartbeats 1800000 in
-- Compare each sampled word with its genuine whole physical twist.
/-- For the original reference pants, a genuine mixed FN chart and its
original marked measure admit the exact two-coefficient sampled trace readout. -/
theorem opening_mixed_fn_coordinates (hL₀ : ∀ i, 0 ≤ L₀ i)
    (C : BorderedWP.ClassicalFNCoordinates D L₀) :
    let I := Fin (pantsDimension g n)
    ∃ (F : BorderedWP.ClassicalFNCoordinates D L₀) (r : I → ℝ) (W : I → Fin 4 → Deck R.val),
      BorderedWP.markedFNMeasure F = BorderedWP.markedFNMeasure C ∧ (∀ j, 0 < r j) ∧
      (∀ (ρ : BorderedWP.MarkedRepresentation P L₀) j l, IsAxial (ρ.val.hom (W j l))) ∧
      ∀ (ρ : BorderedWP.MarkedRepresentation P L₀),
        let L j := physicalLength (ρ.val.hom (W j 0))
        let T (j : I) (l : Fin 4) := 2 * Real.cosh (physicalLength (ρ.val.hom (W j l))/2)
        let A (j : I) := actualOriginTraceCoefficientSamples (L j) (r j) (T j 1) (T j 2) (T j 3)
        (∀ j, 0 < L j ∧ 0 < (A j).1 ∧ 0 < (A j).2) ∧
        (F.chart (BorderedWP.toMarkedClass ρ)).val = (L,fun j =>
          -(Real.log ((A j).2/(A j).1)/(2*r j))) := by
  classical
  intro I
  let X := actualOriginReferenceTraceProfiles D
  have hActive (i : I) {L : Fin n → ℝ}
      (ρ : BorderedWP.MarkedRepresentation P L) (σ : ℝ → BorderedWP.MarkedRepresentation P L)
      (hTw : ∀ t, BorderedWP.PhysicalTwistRelation D i ρ (σ t) t) :
      ∃ c : ℝ, StrictAntiOn (fun t => physicalLength ((σ t).val.hom (X.tracer i))) (Iic c) ∧
        StrictMonoOn (fun t => physicalLength ((σ t).val.hom (X.tracer i))) (Ici c) := by
    obtain ⟨a,b,c,ha,hb,hP⟩ := X.profile i ρ σ hTw
    have h := actual_origin_positive_profile_strict_centres a b c (X.rate i) ha hb (X.rate_pos i)
      (fun t => (hP t).1)
    let E (t : ℝ) := a*Real.exp (X.rate i*t)+b*Real.exp (-(X.rate i*t))+c
    have hh : (fun t => physicalLength ((σ t).val.hom (X.tracer i))) =
      (fun t => 2*Real.arcosh (E t/2)) := funext fun t => (hP t).2
    rw [hh]
    exact h
  obtain ⟨q,hq,hCov,hCent⟩ := mixed_centres hL₀ C X.tracer
    X.spectator hActive X.axial
  obtain ⟨F,hMeasure,hF⟩ := mixed_coordinates C q hq hCov
  obtain ⟨H,hH⟩ := opening_mixed_reference_full_cuff_deck_homs (L₀:=L₀) D
  let W (i : I) : Fin 4 → Deck R.val :=
    ![(D.axis i).deck,H i false (X.tracer i),X.tracer i,H i true (X.tracer i)]
  have hRead (ρ : BorderedWP.MarkedRepresentation P L₀) (i : I) :
      let L := physicalLength (ρ.val.hom (D.axis i).deck)
      let T (l : Fin 4) := 2 * Real.cosh (physicalLength (ρ.val.hom (W i l))/2)
      let A := actualOriginTraceCoefficientSamples L (X.rate i) (T 1) (T 2) (T 3)
      (∀ l, IsAxial (ρ.val.hom (W i l))) ∧ 0 < L ∧ 0 < A.1 ∧ 0 < A.2 ∧
        q i (BorderedWP.toMarkedClass ρ) = Real.log (A.2/A.1)/(2*X.rate i) := by
    intro L T A
    choose σ hσ using fun t : ℝ => (C.physicalTwists ρ i t).exists
    obtain ⟨a,b,c,ha,hb,hProfile⟩ := X.profile i ρ
      σ hσ
    let E (t : ℝ) := a*Real.exp (X.rate i*t)+b*Real.exp (-(X.rate i*t))+c
    have hEval (t : ℝ) : 2 * Real.cosh (physicalLength ((σ t).val.hom (X.tracer i))/2) = E t := by
      have he : physicalLength ((σ t).val.hom (X.tracer i)) =
          2*Real.arcosh (E t/2) := (hProfile t).2
      rw [he,show ∀ x : ℝ, 2*x/2=x by intro x; ring,
        Real.cosh_arcosh (by linarith only [(hProfile t).1])]
      change 2*(E t/2) = E t
      ring
    have hLen₀ : physicalLength ((σ 0).val.hom (X.tracer i)) =
        physicalLength (ρ.val.hom (X.tracer i)) := by
      rw [←mixed_word_rep hL₀,←mixed_word_rep hL₀,
        ←opening_mixed_physical_twist_eq_of_relation C i ρ (σ 0) 0 (hσ 0),
        opening_mixed_physical_twist_zero]
    have hPlus : (σ L).val.hom (X.tracer i) = ρ.val.hom (W i 3) := by
      have h := hH i true ρ (σ L) (hσ L)
      exact congrArg (fun f : Deck R.val →* PSL2 => f (X.tracer i)) h
    have hMinus : (σ (-L)).val.hom (X.tracer i) = ρ.val.hom (W i 1) := by
      have h := hH i false ρ (σ (-L)) (hσ (-L))
      exact congrArg (fun f : Deck R.val →* PSL2 => f (X.tracer i)) h
    have hM : T 1 = E (-L) := by
      change 2 * Real.cosh (physicalLength (ρ.val.hom (W i 1))/2) = _
      rw [←hMinus,hEval]
    have hZ : T 2 = E 0 := by
      change 2 * Real.cosh (physicalLength (ρ.val.hom (X.tracer i))/2) = _
      rw [←hLen₀,hEval]
    have hP : T 3 = E L := by
      change 2 * Real.cosh (physicalLength (ρ.val.hom (W i 3))/2) = _
      rw [←hPlus,hEval]
    have hL : 0 < L := by
      change 0 < physicalLength (ρ.val.hom (D.axis i).deck)
      rw [←C.actualLength ρ i]
      exact (C.chart (BorderedWP.toMarkedClass ρ)).property i
    have hA : A = (a,b) := by
      change actualOriginTraceCoefficientSamples L (X.rate i) (T 1) (T 2) (T 3) = _
      rw [hM,hZ,hP]
      exact actual_origin_trace_coefficients_eq_samples L (X.rate i) a b c hL (X.rate_pos i)
    have hAx (l : Fin 4) : IsAxial (ρ.val.hom (W i l)) := by
      fin_cases l
      · let l := WP.V5.Stage1.CoherentLift.classicalLift (Deck R.val) R.val.property.2
        let _ := WP.V5.Stage1.CoherentLift.classicalLift_discrete (Deck R.val) R.val.property.2
        let _ := WP.V5.Stage1.CoherentLift.classicalLift_free (Deck R.val) R.val.property.2
        exact marked_reference_axis_is_axial ρ l (D.axis i)
      · change IsAxial (ρ.val.hom (W i 1))
        rw [←hMinus]
        exact X.axial i (σ (-L))
      · exact X.axial i ρ
      · change IsAxial (ρ.val.hom (W i 3))
        rw [←hPlus]
        exact X.axial i (σ L)
    refine ⟨hAx,hL,hA.symm ▸ ha,hA.symm ▸ hb,?_⟩
    let f (t : ℝ) := mixedWordLength hL₀ (X.tracer i)
      (openingPhysicalTwist C i (BorderedWP.toMarkedClass ρ) t)
    have hfEval (t : ℝ) : f t = 2 * Real.arcosh (E t/2) := by
      unfold f
      rw [opening_mixed_physical_twist_eq_of_relation C i ρ (σ t) t (hσ t),
        mixed_word_rep hL₀]
      exact (hProfile t).2
    let z := Real.log (A.2/A.1)/(2*X.rate i)
    have hz (t : ℝ) (ht : t ≠ z) : E z < E t := by
      dsimp only [z] at ht ⊢
      rw [hA] at ht ⊢
      exact actual_origin_trace_centre_readout a b c (X.rate i) ha hb (X.rate_pos i) t ht
    obtain ⟨hL',hR'⟩ := hCent i (BorderedWP.toMarkedClass ρ)
    have hUnique := is_unique_minimum_of_strict_twist_centre hL' hR'
    have hMin (t : ℝ) : f (q i (BorderedWP.toMarkedClass ρ)) ≤ f t := by
      rcases le_or_gt t (q i (BorderedWP.toMarkedClass ρ)) with h | h
      · exact hL'.antitoneOn h (mem_Iic.mpr le_rfl) h
      · exact hR'.monotoneOn (mem_Ici.mpr le_rfl) h.le h.le
    apply hUnique.unique hMin
    intro t
    change f z ≤ f t
    by_cases ht : t = z
    · rw [ht]
    · rw [hfEval,hfEval]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact ((Real.arcosh_lt_arcosh (by linarith only [(hProfile z).1])
        (by linarith only [(hProfile t).1])).mpr (by linarith only [hz t ht])).le
  refine ⟨F,X.rate,W,hMeasure,X.rate_pos,fun ρ i l => (hRead ρ i).1 l,?_⟩
  intro ρ
  refine ⟨fun j => ⟨(hRead ρ j).2.1,(hRead ρ j).2.2.1,(hRead ρ j).2.2.2.1⟩,?_⟩
  rw [hF]
  refine Prod.ext (funext fun j => C.actualLength ρ j) (funext fun j => ?_)
  exact congrArg Neg.neg (hRead ρ j).2.2.2.2

end WP.V5.Brownian.BC.OpeningHead
