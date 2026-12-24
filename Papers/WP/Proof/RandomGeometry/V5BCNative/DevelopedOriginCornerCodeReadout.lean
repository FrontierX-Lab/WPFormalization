import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginFoldedEndpointBorel
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.PrefixMeasurability
import Mathlib.MeasureTheory.Function.Floor

/-! The actual corner values are Borel in each original address of the
finite code. The old root has phase zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry CodeCoordinates
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

private theorem measurableSet_origin_nontrivial_code :
    MeasurableSet {t : StrictFiniteTree 0 | 2 ≤ t.val.1.numLeaves} :=
  (Common.Followup.measurable_nonrootLeaves.comp measurable_subtype_coe)
    ((Set.to_countable (Ici (2:ℕ))).measurableSet)

private def originCodeAngles (p : List Bool) (t : StrictFiniteTree 0) : Option (ℝ × ℝ) :=
  (trace (.inl t.val) p).bind (fun q => nodeAngles (.inl t.val) q.1)

private theorem measurable_originCodeAngles (p : List Bool) : Measurable (originCodeAngles p) :=
  (measurable_trace_angles p).comp (measurable_inl.comp measurable_subtype_coe)

private theorem origin_parent_valid_cubic (t : StrictFiniteTree 0) (p : List Bool) (b : Bool)
    (h : ValidAddress (.inl t.val) (p++[b])) :
    ValidAddress (.inl t.val) p ∧ (originCodeAngles p t).isSome := by
  unfold ValidAddress at h
  rw [FirstCut.trace_append_one] at h
  cases ht : trace (.inl t.val) p with
  | none => simp [ht] at h
  | some s =>
    constructor
    · simp [ValidAddress,ht]
    · cases hs : s.1 with
      | finite T =>
        cases T with
        | nil => simp [ht,hs,nextState] at h
        | node ab L R => simp [originCodeAngles,ht,hs,nodeAngles]
      | spine n => simp [ht,hs,nextState] at h

/-- A valid noninitial child address descends from an actual cubic parent. -/
theorem original_parent_cubic_of_child_valid (t : StrictFiniteTree 0) (p : List Bool) (b : Bool)
    (h : ValidAddress (.inl t.val) (p++[b])) (hp : ValidAddress (.inl t.val) p) :
    (vertexAngles (.inl t.val) (addressVertex (.inl t.val) p hp)).isSome :=
  (origin_parent_valid_cubic t p b h).2

/-- For every fixed original cubic tag, the literal normalized root
abscissa is Borel in the original finite code. -/
theorem exists_finiteOrigin_cubic_code_abscissa (F : ClassicalFiniteGeometrySource)
    (p : List Bool) (j : Fin 3) :
    ∃ f : StrictFiniteTree 0 → ℝ, Measurable f ∧ ∀ t, f t ∈ Ico (0:ℝ) 1 ∧
      ∀ (_hN : 2 ≤ t.val.1.numLeaves) (hp : ValidAddress (.inl t.val) p),
        let R := F.realize t
        let P := finiteOriginUnitFrame t R
        let v := addressVertex (.inl t.val) p hp
        (vertexAngles (.inl t.val) v).isSome →
        ∃ (δ : R.cusps.lift.group) (y : ℍ),
          let S := P⁻¹*(δ:SL(2,ℝ))
          finiteOriginKleinDualCenter t R (v,1) = klein y ∧
          kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (finiteOriginKleinTileCorner t R (v,1) j) =
            Complex.I ∧
          S • y ∈ frontier (originHeightCell R.cusps.lift.group P) ∧ f t = (S • y).re := by
  classical
  let W : Set (StrictFiniteTree 0) := {t | 2 ≤ t.val.1.numLeaves ∧
    ValidAddress (.inl t.val) p ∧ (originCodeAngles p t).isSome}
  have hW : MeasurableSet W := measurableSet_origin_nontrivial_code.inter
    (((measurableSet_validAddress p).preimage (measurable_inl.comp measurable_subtype_coe)).inter
      (measurableSet_eq_fun (measurable_isSome.comp (measurable_originCodeAngles p)) measurable_const))
  let v (x : W) := addressVertex (.inl x.val.val) p x.property.2.1
  obtain ⟨g,hg,hGeom⟩ := exists_measurable_finiteOrigin_cubic_corner_red_point
    F (fun x : W => x.val) measurable_subtype_coe (fun x => x.property.1) v
    (by exact measurable_const) (fun x => x.property.2.2) j
  let f (t : StrictFiniteTree 0) := if ht : t ∈ W then (g ⟨t,ht⟩).re else 0
  have hf : Measurable f := Measurable.dite
    (UpperHalfPlane.continuous_re.measurable.comp hg) measurable_const hW
  refine ⟨f,hf,fun t => ⟨?_,fun hN hp hV => ?_⟩⟩
  · by_cases ht : t ∈ W
    · dsimp only [f]
      rw [dite_eq_left ht]
      exact (hGeom ⟨t,ht⟩).1
    · dsimp only [f]
      rw [dite_eq_right ht]
      exact ⟨le_rfl,zero_lt_one⟩
  · have ht : t ∈ W := ⟨hN,hp,hV⟩
    obtain ⟨_,hRed,δ,hI,hY⟩ := hGeom ⟨t,ht⟩
    let S := (finiteOriginUnitFrame t (F.realize t))⁻¹*(δ:SL(2,ℝ))
    let y := S⁻¹ • g ⟨t,ht⟩
    have hA : S • y = g ⟨t,ht⟩ := smul_inv_smul S _
    refine ⟨δ,y,hY.symm,hI,?_,?_⟩
    · change S • y ∈ _
      rwa [hA]
    · change f t = (S • y).re
      dsimp only [f]
      rw [hA,dite_eq_left ht]

/-- For every fixed non-root folded tag, the literal normalized ideal
abscissa is Borel in the original finite code. Its outgoing mark is
the actual corner of the adjacent original cubic vertex. -/
theorem exists_finiteOrigin_folded_code_abscissa (F : ClassicalFiniteGeometrySource)
    (p : List Bool) :
    ∃ f : StrictFiniteTree 0 → ℝ, Measurable f ∧ ∀ t, f t ∈ Ico (0:ℝ) 1 ∧
      ∀ (_hN : 2 ≤ t.val.1.numLeaves) (hp : ValidAddress (.inl t.val) p),
        let R := F.realize t
        let P := finiteOriginUnitFrame t R
        let v := addressVertex (.inl t.val) p hp
        vertexAngles (.inl t.val) v = none →
        ∃ δ : R.cusps.lift.group,
          let S := P⁻¹*(δ:SL(2,ℝ))
          let G := finiteOriginKleinTileCorner t R (v,1)
          let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G 2)
          kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G 0) = Complex.I ∧
          q ≠ Complex.I ∧ f t = Int.fract (q.re/(1-q.im)) := by
  classical
  induction p using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => 0,measurable_const,fun t => ⟨⟨le_rfl,zero_lt_one⟩,fun hN hp hL => ?_⟩⟩
    have h := OpeningHead.old_opening_adjacent_vertex_angles t.val hN
    change vertexAngles (.inl t.val) (addressVertex (.inl t.val) [] hp) =
      some (OpeningHead.openingHeadAngles t.val) at h
    rw [hL] at h
    cases h
  | append_singleton p b _ =>
    let W : Set (StrictFiniteTree 0) := {t | 2 ≤ t.val.1.numLeaves ∧
      ValidAddress (.inl t.val) (p++[b]) ∧ originCodeAngles (p++[b]) t = none}
    have hLeaf : MeasurableSet {t | originCodeAngles (p++[b]) t = none} := by
      have hEq : {t | originCodeAngles (p++[b]) t = none} =
          {t | (originCodeAngles (p++[b]) t).isSome = false} := by
        ext t
        simp
      rw [hEq]
      exact measurableSet_eq_fun (measurable_isSome.comp (measurable_originCodeAngles (p++[b])))
        measurable_const
    have hW : MeasurableSet W := measurableSet_origin_nontrivial_code.inter
      (((measurableSet_validAddress (p++[b])).preimage (measurable_inl.comp measurable_subtype_coe)).inter
        hLeaf)
    let v (x : W) := addressVertex (.inl x.val.val) (p++[b]) x.property.2.1
    let w (x : W) := addressVertex (.inl x.val.val) p
      (origin_parent_valid_cubic x.val p b x.property.2.1).1
    let R (x : W) := F.realize x.val
    let i (x : W) := (R x).leafLabels.symm ⟨v x,x.property.2.2⟩
    let k : Fin 3 := if b then 2 else 1
    have hV (x : W) : ((R x).leafLabels (i x)).val = v x :=
      congrArg Subtype.val ((R x).leafLabels.apply_symm_apply ⟨v x,x.property.2.2⟩)
    have hmV : Measurable (fun x : W => ((R x).leafLabels (i x)).val.val) := by
      have h : (fun x : W => ((R x).leafLabels (i x)).val.val) = fun _ => some (p++[b]) := by
        funext x
        rw [hV]
        rfl
      rw [h]
      exact measurable_const
    have hS (x : W) : AdjacentSides (.inl x.val.val) (w x) k (v x) 0 :=
      ⟨rfl,p++[b],rfl,.inr ⟨p,b,rfl,rfl,rfl⟩⟩
    obtain ⟨_,r,_,hr,hGeom⟩ := exists_measurable_finiteOrigin_folded_visit_endpoint F
      (fun x : W => x.val) measurable_subtype_coe (fun x => x.property.1)
      w measurable_const (fun x => (origin_parent_valid_cubic x.val p b x.property.2.1).2)
      k i hmV (fun x => .inr (hV x ▸ hS x))
    let f (t : StrictFiniteTree 0) := if ht : t ∈ W then Int.fract (r ⟨t,ht⟩) else 0
    have hf : Measurable f := Measurable.dite hr.fract measurable_const hW
    refine ⟨f,hf,fun t => ⟨?_,fun hN hp hL => ?_⟩⟩
    · by_cases ht : t ∈ W
      · dsimp only [f]
        rw [dite_eq_left ht]
        exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
      · dsimp only [f]
        rw [dite_eq_right ht]
        exact ⟨le_rfl,zero_lt_one⟩
    · have ht : t ∈ W := ⟨hN,hp,hL⟩
      let x : W := ⟨t,ht⟩
      obtain ⟨δ,_,_,_,_,_,hInf,_,_,hQ,hRe,_⟩ := hGeom x
      let P := finiteOriginUnitFrame t (F.realize t)
      let S := P⁻¹*(δ:SL(2,ℝ))
      let G := finiteOriginKleinTileCorner t (F.realize t) (v x,1)
      let H := finiteOriginKleinTileCorner t (F.realize t) (w x,1)
      have h' := actual_finite_klein_seam_corners (R x).geometry.atlas
        (w x) (v x) k 0 (hS x) (finiteOriginKleinChart t (R x) (w x))
        (finiteOriginKleinChart t (R x) (v x)) 1
        (finiteOriginKleinChart_mk t (R x) (w x)) (finiteOriginKleinChart_mk t (R x) (v x))
      have hE : H (k+1) = G 0 := h'.2.1
      have hI : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G 0) = Complex.I :=
        (congrArg _ hE.symm).trans hInf
      rw [hV x] at hQ hRe
      refine ⟨δ,hI,hQ,?_⟩
      dsimp only [f]
      rw [dite_eq_left ht,hRe]

/-- All three kinds of original contour corner tag have a jointly Borel
root abscissa. At a true cubic or folded address its value is the
abscissa of the corresponding original point modulo the unit period. -/
theorem exists_finiteOrigin_contour_tag_root_abscissas (F : ClassicalFiniteGeometrySource) :
    ∃ f : StrictFiniteTree 0 → Option (List Bool × Option (Fin 3)) → ℝ,
      Measurable (fun q : StrictFiniteTree 0 × Option (List Bool × Option (Fin 3)) => f q.1 q.2) ∧
      (∀ t, f t none = 0) ∧ (∀ t a, f t a ∈ Ico (0:ℝ) 1) ∧
      ∀ t (_hN : 2 ≤ t.val.1.numLeaves) p (hp : ValidAddress (.inl t.val) p),
        let R := F.realize t
        let P := finiteOriginUnitFrame t R
        let v := addressVertex (.inl t.val) p hp
        let G := finiteOriginKleinTileCorner t R (v,1)
        ((vertexAngles (.inl t.val) v).isSome → ∀ j : Fin 3,
          ∃ (δ : R.cusps.lift.group) (y : ℍ), let S := P⁻¹*(δ:SL(2,ℝ))
            finiteOriginKleinDualCenter t R (v,1) = klein y ∧
            kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I ∧
            S • y ∈ frontier (originHeightCell R.cusps.lift.group P) ∧
            f t (some (p,some j)) = (S • y).re) ∧
        (vertexAngles (.inl t.val) v = none →
          ∃ δ : R.cusps.lift.group, let S := P⁻¹*(δ:SL(2,ℝ))
            let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G 2)
            kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G 0) = Complex.I ∧
            q ≠ Complex.I ∧ f t (some (p,none)) = Int.fract (q.re/(1-q.im))) := by
  choose g hg hC using exists_finiteOrigin_cubic_code_abscissa F
  choose h hh hL using exists_finiteOrigin_folded_code_abscissa F
  let f (t : StrictFiniteTree 0) : Option (List Bool × Option (Fin 3)) → ℝ
    | none => 0
    | some (p,none) => h p t
    | some (p,some j) => g p j t
  refine ⟨f,?_,fun _ => rfl,?_,?_⟩
  · apply measurable_prod_option
    · exact measurable_const
    · let r : (StrictFiniteTree 0 × List Bool) × Option (Fin 3) → ℝ
        | ((t,p),none) => h p t
        | ((t,p),some j) => g p j t
      have hr : Measurable r := by
        apply measurable_prod_option
        · exact measurable_from_prod_countable_left hh
        · apply measurable_from_prod_countable_left
          intro j
          exact measurable_from_prod_countable_left (fun p => hg p j)
      have hEq : (fun q : StrictFiniteTree 0 × (List Bool × Option (Fin 3)) => f q.1 (some q.2)) =
          r ∘ (fun q => ((q.1,q.2.1),q.2.2)) := by
        funext q
        rcases q with ⟨t,p,j⟩
        cases j <;> rfl
      change Measurable (fun q : StrictFiniteTree 0 × (List Bool × Option (Fin 3)) => f q.1 (some q.2))
      rw [hEq]
      exact hr.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  · intro t a
    rcases a with _ | ⟨p,j⟩
    · exact ⟨le_rfl,zero_lt_one⟩
    · cases j with
      | none => exact (hL p t).1
      | some j => exact (hC p j t).1
  · intro t hN p hp
    exact ⟨fun hV j => (hC p j t).2 hN hp hV,fun hV => (hL p t).2 hN hp hV⟩

end WP.V5.Brownian.BC
