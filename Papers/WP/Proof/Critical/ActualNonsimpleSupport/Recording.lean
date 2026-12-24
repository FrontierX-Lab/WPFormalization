import Papers.WP.Proof.Critical.ActualNonsimpleSupport.Existence
import Papers.WP.Proof.Critical.ShortConfigurationRecordingPieceCut
import Papers.WP.Proof.Geometry.PackingLocalArea

/-! Actual large-genus support exclusion and its nonempty boundary cut.
The complete original single-curve record supplies the physical4L bound.
No support, filling, incidence or recording estimate is an added source field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.NonsimpleArea
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortFullFillingGeometry WP.Critical.ShortConfiguration
open scoped BigOperators

/-- A short full piece cannot cover an ambient surface of larger physical
complexity. Its actual complete formal boundary is therefore nonempty. -/
theorem single_curve_piece_image_proper_and_boundaries_pos
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (γ : B.curves.Primitive) (Q : SingleCurvePieceData B γ)
    (D : IntrinsicRegionData B Q.piece)
    (hlarge : 2 * B.curves.length γ / Real.pi < (B.negativeEuler : ℝ)) :
    Q.piece.point '' intrinsicInterior Q.piece.model ≠ univ ∧
      0 < Q.piece.model.boundaries := by
  have hproper : Q.piece.point '' intrinsicInterior Q.piece.model ≠ univ := by
    intro hwhole
    have harea : B.surface.area univ = Q.piece.model.surface.area univ := by
      rw [← D.area_image, hwhole]
    have he := negativeEuler_eq_of_area_eq B Q.piece.model harea
    have hbound := singleCurvePiece_negativeEuler_le B γ Q
    rw [← he] at hbound
    exact (not_lt_of_ge hbound) hlarge
  refine ⟨hproper, ?_⟩
  have hsurj : Function.Surjective B.surface.project := by
    intro p
    obtain ⟨z, _hz, he⟩ := B.surface.surjective_on_domain p
    exact ⟨z, he⟩
  have hconn : IsPreconnected (univ : Set B.surface.Point) := by
    rw [← hsurj.range_eq]
    exact isPreconnected_range (B.surface.continuous_project hc)
  let : PreconnectedSpace B.surface.Point := preconnectedSpace_iff_univ.mpr hconn
  have hne : (Q.piece.point '' intrinsicInterior Q.piece.model).Nonempty := by
    obtain ⟨p, hp⟩ := primitive_trace_nonempty B γ
    exact ⟨p, Q.contains hp⟩
  by_contra hzero
  have hz : Q.piece.model.boundaries = 0 := by omega
  have hf : frontier (Q.piece.point '' intrinsicInterior Q.piece.model) = ∅ := by
    rw [D.frontier_image]
    ext p
    simp [hz]
  exact hproper ((isClopen_iff_frontier_eq_empty.mpr hf).eq_univ hne)

/-- Source appG's large-genus nonsimple filled piece has a NONEMPTY actual
short boundary cut. Every original formal slot has its unique deduplicated
edge label, and every edge retains a slot. Actual cut realizations identify
one unique SAME-image component with the source Euler budget. Repeated slots
are retained; no two-sided completion or recording multiplicity is claimed. -/
theorem exists_short_nonempty_filling_cut
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (γ : H.Primitive g n X)
    (hns : ¬H.simple γ) (L : ℝ) (hlength : H.length γ ≤ L)
    (hlarge : L / Real.pi + 1 < (g : ℝ)) :
    ∃ Q : SingleCurvePieceData (A.model g n X) (A.primitiveEquiv g n X γ),
      IntrinsicRegionData (A.model g n X) Q.piece ∧
      IntrinsicBoundaryData (A.model g n X) Q.piece ∧
      (∃ β : Q.piece.model.curves.Primitive,
        Q.piece.primitiveProjection β = A.primitiveEquiv g n X γ ∧
        Q.piece.model.curves.trace β ⊆ intrinsicInterior Q.piece.model ∧
        FullFilling Q.piece.model Q.piece.boundary β) ∧
      Q.piece.point '' intrinsicInterior Q.piece.model ≠ univ ∧
      0 < Q.piece.model.boundaries ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.ceil (2 * L / Real.pi + 2) ∧
        ∃ κ : Fin k → H.Primitive g n X, ∃ o : T.Orbit g n k,
          ∃ hκ : T.orbitMem o X κ,
          (∑ e, H.length (κ e)) ≤ 2 * L ∧
          (∀ j : Fin Q.piece.model.boundaries, ∃! e : Fin k,
            A.primitiveEquiv g n X (κ e) =
              Q.piece.primitiveProjection (Q.piece.boundary.curve j)) ∧
          (∀ e : Fin k, ∃ j : Fin Q.piece.model.boundaries,
            A.primitiveEquiv g n X (κ e) =
              Q.piece.primitiveProjection (Q.piece.boundary.curve j)) ∧
          ∀ R : CutComponentRealization A T o X κ hκ,
            ∀ _AR : ∀ c, IntrinsicRegionData (A.model g n X) (R.piece c),
            ∃! c : Fin (T.cut o).components,
              Q.piece.point '' intrinsicInterior Q.piece.model =
                (R.piece c).point '' intrinsicInterior (R.piece c).model ∧
              (((R.piece c).model.negativeEuler : ℕ) : ℝ) ≤ 2 * L / Real.pi := by
  classical
  let B := A.model g n X
  let δ := A.primitiveEquiv g n X γ
  have hnonsimple : ¬SimpleTrace B δ := fun hs => hns ((AC.simple_iff g n X γ).mpr hs)
  obtain ⟨Q, QD, QB, _hminimal, hfill⟩ :=
    exists_single_curve_piece_fullFilling B (AC.complete_domain g n X) δ hnonsimple
  have hγ : B.curves.length δ ≤ L := (A.length_eq g n X γ).trans_le hlength
  have hEuler : (Q.piece.model.negativeEuler : ℝ) ≤ 2 * L / Real.pi :=
    (singleCurvePiece_negativeEuler_le B δ Q).trans
      (div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le)
  have htop : B.negativeEuler + 2 = 2 * g + n := by
    simpa only [B, (A.topology g n X).1, (A.topology g n X).2,
      A.cusped g n X, Nat.add_zero] using (A.model g n X).euler_eq
  have htopR : (B.negativeEuler : ℝ) + 2 = 2 * (g : ℝ) + (n : ℝ) := by
    exact_mod_cast htop
  have hcomplex : 2 * B.curves.length δ / Real.pi < (B.negativeEuler : ℝ) := by
    have hratio : 2 * B.curves.length δ / Real.pi ≤ 2 * L / Real.pi :=
      div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
    have hscale : 2 * L / Real.pi = 2 * (L / Real.pi) := by ring
    rw [hscale] at hratio
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hproper, hboundary⟩ := single_curve_piece_image_proper_and_boundaries_pos
    B (AC.complete_domain g n X) δ Q QD hcomplex
  let b : Fin Q.piece.model.boundaries → B.curves.Primitive :=
    fun j => Q.piece.primitiveProjection (Q.piece.boundary.curve j)
  let s : Finset B.curves.Primitive := Finset.univ.image b
  have hsimple : ∀ ε ∈ s, SimpleTrace B ε := by
    intro ε hε
    obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp hε
    exact Q.piece.boundary_simple j
  have hdisjoint : ∀ ε ∈ s, ∀ η ∈ s, ε ≠ η →
      Disjoint (B.curves.trace ε) (B.curves.trace η) := by
    intro ε hε η hη hne
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hε
    obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp hη
    exact QB.disjoint i j hne
  obtain ⟨κ, o, hκ, hlen, hcover⟩ :=
    exists_actual_cut_of_geodesics A T AC X s hsimple hdisjoint
  have hspos : 1 ≤ s.card := by
    apply Finset.card_pos.mpr
    exact ⟨b ⟨0, hboundary⟩, Finset.mem_image.mpr ⟨⟨0, hboundary⟩, by simp, rfl⟩⟩
  have hboundarycap : Q.piece.model.boundaries ≤ Q.piece.model.negativeEuler + 2 := by
    have he := Q.piece.model.euler_eq
    omega
  have hcard : s.card ≤ Nat.ceil (2 * L / Real.pi + 2) := by
    have hs : s.card ≤ Q.piece.model.boundaries := by
      exact (Finset.card_image_le).trans_eq (by simp)
    have hsr : (s.card : ℝ) ≤ (Q.piece.model.negativeEuler : ℝ) + 2 := by
      exact_mod_cast hs.trans hboundarycap
    exact_mod_cast (show (s.card : ℝ) ≤ 2 * L / Real.pi + 2 by linarith).trans
      (Nat.le_ceil _)
  have hbudget : (∑ ε ∈ s, B.curves.length ε) ≤ boundaryLength Q.piece.boundary := by
    calc
      _ ≤ ∑ ε ∈ s, ∑ i ∈ Finset.univ.filter (fun i => b i = ε),
          B.curves.length (b i) := by
        apply Finset.sum_le_sum
        intro ε hε
        obtain ⟨j, _hj, he⟩ := Finset.mem_image.mp hε
        rw [← he]
        exact Finset.single_le_sum (fun i _hi => (B.curves.representative (b i)).period_pos.le)
          (by simp)
      _ = ∑ i, B.curves.length (b i) := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ) (t := s) (g := b)
        (fun i _hi => Finset.mem_image.mpr ⟨i, by simp, rfl⟩)
        (fun i => B.curves.length (b i))
      _ = boundaryLength Q.piece.boundary := by
        apply Finset.sum_congr rfl
        intro i _hi
        exact Q.piece.length_preserved (Q.piece.boundary.curve i)
  refine ⟨Q, QD, QB, hfill, hproper, hboundary, s.card, hspos, hcard,
    κ, o, hκ, ?_, ?_, ?_, ?_⟩
  · exact hlen.le.trans (hbudget.trans
      (Q.boundary_length_le.trans (mul_le_mul_of_nonneg_left hγ (by norm_num))))
  · intro j
    obtain ⟨e, he⟩ := (hcover (b j)).mp (Finset.mem_image.mpr ⟨j, by simp, rfl⟩)
    refine ⟨e, he, ?_⟩
    intro f hf
    exact T.orbit_injective o X κ hκ ((A.primitiveEquiv g n X).injective (hf.trans he.symm))
  · intro e
    have hm : A.primitiveEquiv g n X (κ e) ∈ s := (hcover _).mpr ⟨e, rfl⟩
    obtain ⟨j, _hj, he⟩ := Finset.mem_image.mp hm
    exact ⟨j, he.symm⟩
  · intro R AR
    let U := Q.piece.point '' intrinsicInterior Q.piece.model
    have hf : frontier U = ⋃ e, B.curves.trace (A.primitiveEquiv g n X (κ e)) := by
      rw [QD.frontier_image]
      ext p
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨j, hj⟩
        obtain ⟨e, he⟩ := (hcover (b j)).mp (Finset.mem_image.mpr ⟨j, by simp, rfl⟩)
        exact ⟨e, by simpa only [he] using hj⟩
      · rintro ⟨e, he⟩
        have hm : A.primitiveEquiv g n X (κ e) ∈ s := (hcover _).mpr ⟨e, rfl⟩
        obtain ⟨j, _hj, hje⟩ := Finset.mem_image.mp hm
        exact ⟨j, by simpa only [← hje] using he⟩
    have havoid : U ⊆ cutComplement A κ := by
      intro p hp e he
      have hfront : p ∈ frontier U := hf.symm ▸ Set.mem_iUnion.mpr ⟨e, he⟩
      exact hfront.2 (Q.piece.image_open.interior_eq.symm ▸ hp)
    have hne : U.Nonempty := by
      obtain ⟨p, hp⟩ := primitive_trace_nonempty B δ
      exact ⟨p, Q.contains hp⟩
    obtain ⟨c, hc, huniq⟩ := open_region_eq_actual_cut_piece R U
      Q.piece.image_open Q.piece.image_connected hne havoid hf.subset
    have heuler : (R.piece c).model.negativeEuler = Q.piece.model.negativeEuler := by
      apply negativeEuler_eq_of_area_eq
      exact (AR c).area_image.symm.trans
        ((congrArg B.surface.area hc.symm).trans QD.area_image)
    refine ⟨c, ⟨hc, ?_⟩, ?_⟩
    · rw [heuler]
      exact hEuler
    · intro d hd
      exact huniq d hd.1

end WP.V5.Stage1.NonsimpleArea
