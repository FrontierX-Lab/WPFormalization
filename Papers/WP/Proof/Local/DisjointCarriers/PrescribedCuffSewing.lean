import Papers.WP.Proof.Local.DisjointCarriers.ActualSeamHolonomy
import Papers.WP.Proof.Local.GenuineCutModuli.Objects
import Papers.WP.Proof.Geometry.BoundaryOutsidePingPong

/-! Simultaneous edgewise geometric sewing data on the actual prescribed
bordered representations. Here an edge is still a local identification of
two universal-cover boundaries. The same representation may supply both
formal incidences of a loop. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Local.Representation
open WP.V5.Local.FN (physicalLength)
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicCollar

private theorem core_axis_frame (H : Subgroup PSL2) (a : PSL2)
    (hax : IsAxial a) (hfrontier : axisSet a ⊆ frontier (coreDomain H))
    (hint : (interior (coreDomain H)).Nonempty) (L : ℝ) (hL : physicalLength a = L) :
    ∃ (P : SL(2, ℝ)) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
      axisSet a = range (conjugateAxis P) ∧
      (∀ z ∈ coreDomain H, 0 ≤ (P⁻¹ • z).re) ∧
      a ^ sign = project (P * diagonal L * P⁻¹) := by
  obtain ⟨α, hα, T, hT, htr⟩ := hax
  obtain ⟨A, hαA, ha⟩ := actual_axis_frame a α hα T hT htr
  have hTL : T = L :=
    (psl_period_eq_translationLength a α hα T hT htr).trans hL
  rw [hTL] at ha
  have haxis : axisSet a = range (conjugateAxis A) := by
    rw [axisSet_eq_range a α hα T hT htr, show α = conjugateAxis A from funext hαA]
  obtain ⟨o, ho⟩ := hint
  have hpos_ne : (A⁻¹ • o).re ≠ 0 := by
    intro h0
    have hfo : o ∈ frontier (coreDomain H) :=
      hfrontier (haxis ▸ (frame_axis_iff A o).mpr h0)
    exact disjoint_interior_frontier.le_bot ⟨ho, hfo⟩
  have hside (P : SL(2, ℝ)) (hP : axisSet a = range (conjugateAxis P))
      (hp : 0 < (P⁻¹ • o).re) (z : ℍ) (hz : z ∈ coreDomain H) : 0 ≤ (P⁻¹ • z).re := by
    let i : BoundaryWall (coreDomain H) := ⟨axisSet a, P, hP.symm, hfrontier⟩
    let W := wallFrame (coreDomain H) o ho i
    have eq : range (conjugateAxis P) = range (conjugateAxis W) :=
      hP.symm.trans (wallFrame_spec (coreDomain H) o ho i).1.symm
    have hpW : 0 < (W⁻¹ • o).re := (wallFrame_spec (coreDomain H) o ho i).2
    apply le_of_not_gt
    intro hneg
    exact (not_lt_of_ge (wall_inside_nonneg (coreDomain H) (coreDomain_convex H) o ho i z hz))
      ((same_axis_positive_negative_iff P W eq o hp hpW z).mp hneg)
  rcases lt_or_gt_of_ne hpos_ne with hn | hp
  · let P := A * quarterTurn
    have hP : axisSet a = range (conjugateAxis P) :=
      haxis.trans (range_conjugateAxis_quarterTurn A).symm
    have hp : 0 < (P⁻¹ • o).re := by
      simpa only [P, mul_inv_rev, mul_smul] using quarterTurn_inv_positive (A⁻¹ • o) hn
    refine ⟨P, -1, Or.inr rfl, hP, hside P hP hp, ?_⟩
    rw [zpow_neg_one, ha, ← map_inv]
    exact congrArg project (quarterTurn_frameTranslation A L).symm
  · refine ⟨A, 1, Or.inl rfl, haxis, hside A haxis hp, ?_⟩
    rwa [zpow_one]

/-- The prescribed opposite-side cuff map sends each open exterior
halfplane to the other open interior halfplane. -/
theorem actual_opposite_core_cuff_sew_with_halfplanes (H K : Subgroup PSL2) (a b : PSL2)
    (hax : IsAxial a) (hbx : IsAxial b)
    (hf : axisSet a ⊆ frontier (coreDomain H)) (hg : axisSet b ⊆ frontier (coreDomain K))
    (hi : (interior (coreDomain H)).Nonempty) (hj : (interior (coreDomain K)).Nonempty)
    (L τ : ℝ) (hLa : physicalLength a = L) (hLb : physicalLength b = L) :
    ∃ (P Q : SL(2, ℝ)) (g : PSL2) (sa sb : ℤ),
      (sa = 1 ∨ sa = -1) ∧ (sb = 1 ∨ sb = -1) ∧
      axisSet a = range (conjugateAxis P) ∧ axisSet b = range (conjugateAxis Q) ∧
      (∀ t, g • conjugateAxis P t = conjugateAxis Q (τ - t)) ∧
      (fun z : ℍ => g • z) '' coreDomain H ∩ coreDomain K = axisSet b ∧
      (∀ k : ℤ, g * (a ^ sa) ^ k * g⁻¹ = (b ^ sb) ^ (-k)) ∧
      (∀ z ∈ coreDomain H, 0 ≤ (P⁻¹ • z).re) ∧
      (∀ z ∈ coreDomain K, 0 ≤ (Q⁻¹ • z).re) ∧
      (∀ z : ℍ, (P⁻¹ • z).re < 0 ↔ 0 < (Q⁻¹ • (g • z)).re) ∧
      (∀ z : ℍ, 0 < (P⁻¹ • z).re ↔ (Q⁻¹ • (g • z)).re < 0) := by
  obtain ⟨P, sa, hsa, hP, hH, ha⟩ := core_axis_frame H a hax hf hi L hLa
  obtain ⟨Q, sb, hsb, hQ, hK, hb⟩ := core_axis_frame K b hbx hg hj L hLb
  obtain ⟨g, ht, hp, hs, hd⟩ := actual_sew_in_frames P Q L τ
  refine ⟨P, Q, g, sa, sb, hsa, hsb, hP, hQ, ht, ?_, (fun k => ?_), hH, hK, hs, hp⟩
  · ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      refine hQ.symm ▸ (frame_axis_iff Q (g • w)).mpr ?_
      have hle := hK (g • w) hz
      exact le_antisymm (le_of_not_gt fun h => (not_lt_of_ge (hH w hw)) ((hs w).mpr h)) hle
    · intro hz
      obtain ⟨t, rfl⟩ := hQ ▸ hz
      have hw : conjugateAxis P (τ - t) ∈ coreDomain H :=
        (coreDomain_closed H).frontier_subset
          (hf (hP.symm ▸ mem_range_self (τ - t)))
      have hy : conjugateAxis Q t ∈ coreDomain K :=
        (coreDomain_closed K).frontier_subset (hg (hQ.symm ▸ mem_range_self t))
      refine ⟨⟨conjugateAxis P (τ - t), hw, ?_⟩, hy⟩
      change g • (P • axis (τ - t)) = Q • axis t
      rw [ht, sub_sub_cancel]
  · rw [ha, hb]
    exact hd k

/-- The same concrete twist alignment sends the two prescribed convex-core
lifts to opposite sides, with their intersection exactly the second
physical peripheral axis. The two cyclic actions identify in reverse. -/
theorem actual_opposite_core_cuff_sew (H K : Subgroup PSL2) (a b : PSL2)
    (hax : IsAxial a) (hbx : IsAxial b)
    (hf : axisSet a ⊆ frontier (coreDomain H)) (hg : axisSet b ⊆ frontier (coreDomain K))
    (hi : (interior (coreDomain H)).Nonempty) (hj : (interior (coreDomain K)).Nonempty)
    (L τ : ℝ) (hLa : physicalLength a = L) (hLb : physicalLength b = L) :
    ∃ (P Q : SL(2, ℝ)) (g : PSL2) (sa sb : ℤ),
      (sa = 1 ∨ sa = -1) ∧ (sb = 1 ∨ sb = -1) ∧
      axisSet a = range (conjugateAxis P) ∧ axisSet b = range (conjugateAxis Q) ∧
      (∀ t, g • conjugateAxis P t = conjugateAxis Q (τ - t)) ∧
      (fun z : ℍ => g • z) '' coreDomain H ∩ coreDomain K = axisSet b ∧
      (∀ k : ℤ, g * (a ^ sa) ^ k * g⁻¹ = (b ^ sb) ^ (-k)) := by
  obtain ⟨P,Q,g,sa,sb,hsa,hsb,hP,hQ,hTime,hCore,hCyclic,_,_,_,_⟩ :=
    actual_opposite_core_cuff_sew_with_halfplanes H K a b hax hbx hf hg hi hj L τ hLa hLb
  exact ⟨P,Q,g,sa,sb,hsa,hsb,hP,hQ,hTime,hCore,hCyclic⟩

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.GenuineChildCut

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc}
  (W₀ : ClassicalWPSource S)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
  (x : PositiveLengths r)

def prescribedCuffSlot (e : Fin r) (j : Fin 2) :
    Fin (D.boundaryCount (D.edgeVertex (e,j))) :=
  Fintype.equivFin (D.Boundary (D.edgeVertex (e,j))) (Sum.inr ⟨(e,j), rfl⟩)

@[simp] theorem prescribedCuffSlot_length (e : Fin r) (j : Fin 2) :
    D.boundaryLengths x.val (D.edgeVertex (e,j)) (prescribedCuffSlot D e j) = x.val e := by
  let c := D.edgeVertex (e,j)
  let a : D.Boundary c := Sum.inr ⟨(e,j), rfl⟩
  let E := Fintype.equivFin (D.Boundary c)
  have ha : E.symm (E a) = a := E.symm_apply_apply a
  change (match E.symm (E a) with | Sum.inl _ => 0 | Sum.inr f => x.val f.val.1) = x.val e
  rw [ha]

/-- Every positive cuff of the prescribed pieces is one named half-edge,
with distinct slots even on the two ends of a loop. -/
def prescribed_positive_cuff_equiv : (Fin r × Fin 2) ≃
    Σ c : Fin D.components, {i : Fin (D.boundaryCount c) // 0 < D.boundaryLengths x.val c i} := by
  let T := Σ c : Fin D.components, {i : Fin (D.boundaryCount c) // 0 < D.boundaryLengths x.val c i}
  let E (c : Fin D.components) := Fintype.equivFin (D.Boundary c)
  let halfside (s : Fin r × Fin 2) : D.Boundary (D.edgeVertex s) := Sum.inr ⟨s,rfl⟩
  let put (s : Fin r × Fin 2) : T :=
    ⟨D.edgeVertex s,⟨E (D.edgeVertex s) (halfside s),
      (prescribedCuffSlot_length D x s.1 s.2).symm ▸ x.property s.1⟩⟩
  let read (z : T) : Option (Fin r × Fin 2) :=
    match (E z.1).symm z.2.val with
    | Sum.inl _ => none
    | Sum.inr e => some e.val
  apply Equiv.ofBijective put
  constructor
  · have h (s : Fin r × Fin 2) : read (put s) = some s := by
      have hs := (E (D.edgeVertex s)).symm_apply_apply (halfside s)
      dsimp only [read,put]
      rw [hs]
    intro s t he
    exact Option.some.inj ((h s).symm.trans ((congrArg read he).trans (h t)))
  · rintro ⟨c,i,hi⟩
    obtain ⟨k,rfl⟩ := (E c).surjective i
    cases k with
    | inl j =>
      have h₀ : D.boundaryLengths x.val c (E c (Sum.inl j)) = 0 := by
        let a : D.Boundary c := Sum.inl j
        have h : (E c).symm (E c a) = a := (E c).symm_apply_apply a
        change (match (E c).symm (E c a) with | Sum.inl _ => 0 | Sum.inr e => x.val e.val.1) = 0
        rw [h]
      exact (hi.ne' h₀).elim
    | inr ej =>
      obtain ⟨⟨e,j⟩,he⟩ := ej
      change D.edgeVertex (e,j) = c at he
      subst c
      exact ⟨(e,j),rfl⟩

/-- The actual marked PSL generator of this formal incidence of a named edge. -/
def prescribedCuffDeck (ρ : ∀ c, PieceRepresentation W₀ D st x.val c) (e : Fin r) (j : Fin 2) :
    PSL2 :=
  (ρ (D.edgeVertex (e,j))).val.hom
    ((pieceReference W₀ D st (D.edgeVertex (e,j))).generator (prescribedCuffSlot D e j))

section ReferencePieces

variable {R : Fin D.components → CofiniteSurfaceGroup}
  (P : ∀ c : Fin D.components, FN.PeripheralSystem (R c).val (D.boundaryCount c))
  (ρ : ∀ c : Fin D.components, BorderedWP.MarkedRepresentation (P c) (D.boundaryLengths x.val c))

/-- The original cuff generator of a prescribed incidence in a marked piece. -/
def prescribedReferenceCuffDeck (e : Fin r) (j : Fin 2) : PSL2 :=
  (ρ (D.edgeVertex (e,j))).val.hom
    ((P (D.edgeVertex (e,j))).generator (prescribedCuffSlot D e j))

/-- Every original named pair of cuffs with matching positive lengths is
sewn in actual halfplanes using only its two marked representations. -/
theorem actual_prescribed_reference_cuff_sewing_with_halfplanes (τ : Fin r → ℝ) :
    ∀ e : Fin r, ∃ (A₀ A₁ : SL(2, ℝ)) (g : PSL2) (s₀ s₁ : ℤ),
      let a := prescribedReferenceCuffDeck D x P ρ e 0
      let b := prescribedReferenceCuffDeck D x P ρ e 1
      let H := (ρ (D.edgeVertex (e,0))).val.hom.range
      let K := (ρ (D.edgeVertex (e,1))).val.hom.range
      (s₀ = 1 ∨ s₀ = -1) ∧ (s₁ = 1 ∨ s₁ = -1) ∧
      axisSet a = range (conjugateAxis A₀) ∧ axisSet b = range (conjugateAxis A₁) ∧
      (∀ t, g • conjugateAxis A₀ t = conjugateAxis A₁ (τ e - t)) ∧
      (fun z : ℍ => g • z) '' coreDomain H ∩ coreDomain K = axisSet b ∧
      (∀ k : ℤ, g * (a ^ s₀) ^ k * g⁻¹ = (b ^ s₁) ^ (-k)) ∧
      (∀ z ∈ coreDomain H, 0 ≤ (A₀⁻¹ • z).re) ∧
      (∀ z ∈ coreDomain K, 0 ≤ (A₁⁻¹ • z).re) ∧
      (∀ z : ℍ, (A₀⁻¹ • z).re < 0 ↔ 0 < (A₁⁻¹ • (g • z)).re) ∧
      (∀ z : ℍ, 0 < (A₀⁻¹ • z).re ↔ (A₁⁻¹ • (g • z)).re < 0) := by
  intro e
  have hp (j : Fin 2) : 0 < D.boundaryLengths x.val (D.edgeVertex (e,j))
      (prescribedCuffSlot D e j) := by
    simpa only [prescribedCuffSlot_length] using x.property e
  have hLength (j : Fin 2) : physicalLength (prescribedReferenceCuffDeck D x P ρ e j) = x.val e :=
    ((ρ (D.edgeVertex (e,j))).property.boundary_length _ (hp j)).trans
      (prescribedCuffSlot_length D x e j)
  exact actual_opposite_core_cuff_sew_with_halfplanes _ _ _ _
    ((ρ _).property.boundary_axial _ (hp 0)) ((ρ _).property.boundary_axial _ (hp 1))
    ((ρ _).property.boundary_frontier _ (hp 0)) ((ρ _).property.boundary_frontier _ (hp 1))
    (ρ _).property.core_interior_nonempty (ρ _).property.core_interior_nonempty
    (x.val e) (τ e) (hLength 0) (hLength 1)

end ReferencePieces

/-- Keep the two actual halfplanes for each named prescribed edge. -/
theorem actual_prescribed_tuple_cuff_sewing_with_halfplanes
    (ρ : ∀ c, PieceRepresentation W₀ D st x.val c) (τ : Fin r → ℝ) :
    ∀ e : Fin r, ∃ (P Q : SL(2, ℝ)) (g : PSL2) (sa sb : ℤ),
      let a := prescribedCuffDeck W₀ D st x ρ e 0
      let b := prescribedCuffDeck W₀ D st x ρ e 1
      let H := (ρ (D.edgeVertex (e,0))).val.hom.range
      let K := (ρ (D.edgeVertex (e,1))).val.hom.range
      (sa = 1 ∨ sa = -1) ∧ (sb = 1 ∨ sb = -1) ∧
      axisSet a = range (conjugateAxis P) ∧ axisSet b = range (conjugateAxis Q) ∧
      (∀ t, g • conjugateAxis P t = conjugateAxis Q (τ e - t)) ∧
      (fun z : ℍ => g • z) '' coreDomain H ∩ coreDomain K = axisSet b ∧
      (∀ k : ℤ, g * (a ^ sa) ^ k * g⁻¹ = (b ^ sb) ^ (-k)) ∧
      (∀ z ∈ coreDomain H, 0 ≤ (P⁻¹ • z).re) ∧
      (∀ z ∈ coreDomain K, 0 ≤ (Q⁻¹ • z).re) ∧
      (∀ z : ℍ, (P⁻¹ • z).re < 0 ↔ 0 < (Q⁻¹ • (g • z)).re) ∧
      (∀ z : ℍ, 0 < (P⁻¹ • z).re ↔ (Q⁻¹ • (g • z)).re < 0) := by
  exact actual_prescribed_reference_cuff_sewing_with_halfplanes D x
    (pieceReference W₀ D st) ρ τ

/-- Each prescribed edge is sewn on its exact labelled bordered
representations, including edges whose two incidences are on one piece.
This constructs all local seam maps for the prescribed twists. -/
theorem actual_prescribed_tuple_cuff_sewing
    (ρ : ∀ c, PieceRepresentation W₀ D st x.val c) (τ : Fin r → ℝ) :
    ∀ e : Fin r, ∃ (P Q : SL(2, ℝ)) (g : PSL2) (sa sb : ℤ),
      let a := prescribedCuffDeck W₀ D st x ρ e 0
      let b := prescribedCuffDeck W₀ D st x ρ e 1
      let H := (ρ (D.edgeVertex (e,0))).val.hom.range
      let K := (ρ (D.edgeVertex (e,1))).val.hom.range
      (sa = 1 ∨ sa = -1) ∧ (sb = 1 ∨ sb = -1) ∧
      axisSet a = range (conjugateAxis P) ∧ axisSet b = range (conjugateAxis Q) ∧
      (∀ t, g • conjugateAxis P t = conjugateAxis Q (τ e - t)) ∧
      (fun z : ℍ => g • z) '' coreDomain H ∩ coreDomain K = axisSet b ∧
      (∀ k : ℤ, g * (a ^ sa) ^ k * g⁻¹ = (b ^ sb) ^ (-k)) := by
  intro e
  obtain ⟨P,Q,g,sa,sb,hsa,hsb,hP,hQ,hTime,hCore,hCyclic,_,_,_,_⟩ :=
    actual_prescribed_tuple_cuff_sewing_with_halfplanes W₀ D st x ρ τ e
  exact ⟨P,Q,g,sa,sb,hsa,hsb,hP,hQ,hTime,hCore,hCyclic⟩

end WP.V5.Stage1.DisjointCarriers
