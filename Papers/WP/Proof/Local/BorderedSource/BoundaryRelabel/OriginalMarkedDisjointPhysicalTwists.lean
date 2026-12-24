import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualDisjointRetwistWeights
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalMixedSlicePhysicalTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPhysicalTwistUniqueness

/-! Distinct original physical cuffs commute on the actual mixed marked
space. Both orders are computed on the same genuine fine upstairs tree. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.CutTree

private theorem original_fine_retwist_marked_representative
    {R : CofiniteSurfaceGroup} {m n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (A : Fin m → PSLAxis R.val) (i : Fin m) (D : CutSides (A i)) (hA : IsSimpleCut R.val A)
    (rho tau : BorderedWP.MarkedRepresentation P L) (Q : SL(2,ℝ)) (t : ℝ)
    (hQ : NormalizesImageAxis rho.val (A i).deck Q)
    (hTw : (SeparatingPresentation.{0} D ∧ SeparatingTwistRelation D rho.val tau.val Q t) ∨
      (∃ S : NonseparatingSides D, NonseparatingPresentation.{0} S ∧ NonseparatingTwistRelation S rho.val tau.val Q t))
    (o : Vertex R.val A) :
    ∃ sigma : BorderedWP.MarkedRepresentation P L,
      BorderedWP.toMarkedClass sigma = BorderedWP.toMarkedClass tau ∧
      sigma.val.hom = original_fine_retwist_deck A i D hA rho.val Q hQ t o := by
  obtain ⟨c,hC⟩ := original_fine_retwist_reads_raw_physical_twist A i D hA rho.val tau.val Q t hQ hTw o
  obtain ⟨sigma,hClass,hMove⟩ := original_bordered_postconjugated_representative tau c
  exact ⟨sigma,hClass,MonoidHom.ext fun d => (hMove d).trans (hC d).symm⟩

section DisjointActions

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (D : ReferencePants R P g)
  (f : Fin (pantsDimension g n) → BorderedWP.MarkedClass P L → ℝ → BorderedWP.MarkedClass P L)

local notation "cl" => (BorderedWP.toMarkedClass (P := P) (L := L))
local notation "Index" => Fin (pantsDimension g n)
local notation "V" => Vertex R.val D.axis
local notation "Tree" => dualGraph R.val D.axis

/-- A specified normalized frame and its two original topological modes. -/
private def physicalTwistInFrame (i : Index) (rho tau : BorderedWP.MarkedRepresentation P L)
    (Q : SL(2,ℝ)) (t : ℝ) : Prop :=
  (SeparatingPresentation.{0} (D.sides i) ∧ SeparatingTwistRelation (D.sides i) rho.val tau.val Q t) ∨
    ∃ S : NonseparatingSides (D.sides i), NonseparatingPresentation.{0} S ∧
      NonseparatingTwistRelation S rho.val tau.val Q t

private theorem original_twist_frame_of_relation (i : Index)
    {rho tau : BorderedWP.MarkedRepresentation P L} {t : ℝ} {Q : SL(2,ℝ)}
    (h : physicalTwistInFrame D i rho tau Q t) :
    NormalizesImageAxis rho.val (D.axis i).deck Q := by
  rcases h with h | ⟨_,_,h⟩
  · exact h.2.1
  · exact h.1

private theorem original_marked_two_twists_have_tree_words
    (hNative : ∀ (rho : BorderedWP.MarkedRepresentation P L) (i : Fin (pantsDimension g n))
        (Q : SL(2,ℝ)) (t : ℝ), NormalizesImageAxis rho.val (D.axis i).deck Q →
      ∃ tau : BorderedWP.MarkedRepresentation P L, physicalTwistInFrame D i rho tau Q t)
    (hRead : ∀ (rho tau : BorderedWP.MarkedRepresentation P L) (i : Index) (t : ℝ),
      BorderedWP.PhysicalTwistRelation D i rho tau t → f i (cl rho) t = cl tau)
    (hA : IsSimpleCut R.val D.axis) (i j : Index) (hij : i ≠ j)
    (rho tau : BorderedWP.MarkedRepresentation P L) (P₀ Q₀ : SL(2,ℝ))
    (hP₀ : NormalizesImageAxis rho.val (D.axis i).deck P₀)
    (hQ₀ : NormalizesImageAxis rho.val (D.axis j).deck Q₀)
    (s t : ℝ)
    (hTw : physicalTwistInFrame D i rho tau P₀ s)
    (o : V) :
    let hT : (Tree).IsTree := native_dualGraph_isTree R.val D.axis hA
    let w₁ : V → V → PSL2 := original_fine_retwist_weight D.axis i (D.sides i) rho.val P₀ s
    let w₂ : V → V → PSL2 := original_fine_retwist_weight D.axis j (D.sides j) rho.val Q₀ t
    let q : V → PSL2 := treePathProduct (T := (Tree)) hT w₁ o
    let v (a b : V) := q a*w₂ a b*(q a)⁻¹
    ∃ out : BorderedWP.MarkedRepresentation P L,
      cl out = f j (f i (cl rho) s) t ∧ ∀ d : Deck R.val,
        out.val.hom d = treePathProduct hT v o (d • o)*(q (d • o)*rho.val.hom d) := by
  intro hT w₁ w₂ q v
  obtain ⟨sigma,hCl,hSigma⟩ := original_fine_retwist_marked_representative D.axis i (D.sides i) hA
    rho tau P₀ s hP₀ hTw o
  obtain ⟨Q₁,hQ₁,hV⟩ := original_fine_retwist_next_weights D.axis i j (D.sides i) (D.sides j) hA hij
    rho.val P₀ Q₀ hP₀ hQ₀ s t o
  change NormalizesImageAxis (⟨original_fine_retwist_deck D.axis i (D.sides i) hA rho.val P₀ hP₀ s o⟩ :
    Representation R) (D.axis j).deck Q₁ at hQ₁
  have he : sigma.val = ⟨original_fine_retwist_deck D.axis i (D.sides i) hA rho.val P₀ hP₀ s o⟩ := by
    cases hs : sigma.val with
    | mk p =>
      exact congrArg FN.Representation.mk (show p = _ from (congrArg FN.Representation.hom hs).symm.trans hSigma)
  rw [←he] at hQ₁
  change ∀ a b, (Tree).Adj a b → original_fine_retwist_weight D.axis j (D.sides j)
    (⟨original_fine_retwist_deck D.axis i (D.sides i) hA rho.val P₀ hP₀ s o⟩ : Representation R)
      Q₁ t a b = v a b at hV
  rw [←he] at hV
  obtain ⟨tau',hTw'⟩ := hNative sigma j Q₁ t hQ₁
  obtain ⟨out,hOut,hWord⟩ := original_fine_retwist_marked_representative D.axis j (D.sides j) hA
    sigma tau' Q₁ t hQ₁ hTw' o
  have hCl' : cl sigma = f i (cl rho) s := hCl.trans (hRead rho tau i s ⟨P₀,hTw⟩).symm
  refine ⟨out,hOut.trans ((hRead sigma tau' j t ⟨Q₁,hTw'⟩).symm.trans (congrArg (fun x => f j x t) hCl')),
    fun d => ?_⟩
  rw [hWord,original_fine_retwist_deck_eval,hSigma,original_fine_retwist_deck_eval]
  let w₂' := original_fine_retwist_weight D.axis j (D.sides j) sigma.val Q₁ t
  have hInv (a b : V) (_ : (Tree).Adj a b) : w₂' b a = (w₂' a b)⁻¹ :=
    (original_fine_retwist_weight_properties D.axis j (D.sides j) hA sigma.val Q₁ hQ₁ t).1 a b
  have hw₁ (a b : V) (_ : (Tree).Adj a b) : w₁ b a = (w₁ a b)⁻¹ :=
    (original_fine_retwist_weight_properties D.axis i (D.sides i) hA rho.val P₀ hP₀ s).1 a b
  have hw₂ (a b : V) (_ : (Tree).Adj a b) : w₂ b a = (w₂ a b)⁻¹ :=
    (original_fine_retwist_weight_properties D.axis j (D.sides j) hA rho.val Q₀ hQ₀ t).1 a b
  have hD := original_fine_disjoint_retwist_weights D.axis i j (D.sides i) (D.sides j) hA hij
    rho.val P₀ Q₀ hP₀ hQ₀ s t
  have hv : ∀ a b, (Tree).Adj a b → v b a = (v a b)⁻¹ :=
    (disjoint_tree_transport_sequential_eq_joint hT w₁ w₂ hw₁ hw₂ hD o).1
  have hFull := treePathProduct_change_weights hT w₂' v hInv hv (fun _ => 1)
    (fun a b hab => by simpa only [one_mul,inv_one,mul_one] using (hV a b hab).symm) o (d • o)
  change treePathProduct hT w₂' o (d • o)*(q (d • o)*rho.val.hom d) = _
  simp only [hFull,one_mul,inv_one,mul_one]

/-- The actual deformations on distinct original disjoint cuffs commute
on the mixed marked quotient, for their independently specified real times. -/
private theorem original_marked_disjoint_physical_twists_commute_of_normalized_lifts
    (hNative : ∀ (rho : BorderedWP.MarkedRepresentation P L) (i : Fin (pantsDimension g n))
        (Q : SL(2,ℝ)) (t : ℝ), NormalizesImageAxis rho.val (D.axis i).deck Q →
      ∃ tau : BorderedWP.MarkedRepresentation P L, physicalTwistInFrame D i rho tau Q t)
    (hExist : ∀ (rho : BorderedWP.MarkedRepresentation P L) (i : Index) (t : ℝ),
      ∃ tau : BorderedWP.MarkedRepresentation P L, BorderedWP.PhysicalTwistRelation D i rho tau t)
    (hRead : ∀ (rho tau : BorderedWP.MarkedRepresentation P L) (i : Index) (t : ℝ),
      BorderedWP.PhysicalTwistRelation D i rho tau t → f i (cl rho) t = cl tau)
    (i j : Index) (hij : i ≠ j) (x : BorderedWP.MarkedClass P L) (s t : ℝ) :
    f j (f i x s) t = f i (f j x t) s := by
  obtain ⟨rho,rfl⟩ := Quot.exists_rep x
  obtain ⟨tau,P₀,hP₀⟩ := hExist rho i s
  obtain ⟨eta,Q₀,hQ₀⟩ := hExist rho j t
  have hP := original_twist_frame_of_relation D i hP₀
  have hQ := original_twist_frame_of_relation D j hQ₀
  have hA : IsSimpleCut R.val D.axis := ⟨D.simple,D.disjoint⟩
  obtain ⟨o,_,_,_,_,_,_,_⟩ := actual_fine_retained_wall_has_based_shores R.val D.axis i (D.sides i) hA
  obtain ⟨first,hFirst,hFirstWords⟩ := original_marked_two_twists_have_tree_words D f hNative hRead
    hA i j hij rho tau P₀ Q₀ hP hQ s t hP₀ o
  obtain ⟨second,hSecond,hSecondWords⟩ := original_marked_two_twists_have_tree_words D f hNative hRead
    hA j i hij.symm rho eta Q₀ P₀ hQ hP t s hQ₀ o
  change f j (f i (cl rho) s) t = f i (f j (cl rho) t) s
  rw [←hFirst,←hSecond]
  apply congrArg cl
  apply Subtype.ext
  apply congrArg FN.Representation.mk
  apply MonoidHom.ext
  intro d
  simp only [hFirstWords d,hSecondWords d,←mul_assoc]
  apply congrArg (fun z : PSL2 => z*rho.val.hom d)
  let hT : (Tree).IsTree := native_dualGraph_isTree R.val D.axis hA
  let a := original_fine_retwist_weight D.axis i (D.sides i) rho.val P₀ s
  let b := original_fine_retwist_weight D.axis j (D.sides j) rho.val Q₀ t
  have ha (x y : V) (_ : (Tree).Adj x y) : a y x = (a x y)⁻¹ :=
    (original_fine_retwist_weight_properties D.axis i (D.sides i) hA rho.val P₀ hP s).1 x y
  have hb (x y : V) (_ : (Tree).Adj x y) : b y x = (b x y)⁻¹ :=
    (original_fine_retwist_weight_properties D.axis j (D.sides j) hA rho.val Q₀ hQ t).1 x y
  exact disjoint_tree_transport_commutes hT a b ha hb
    (original_fine_disjoint_retwist_weights D.axis i j (D.sides i) (D.sides j) hA hij rho.val P₀ Q₀ hP hQ s t) o (d • o)


/-- Once the original physical twists exist in the given mixed slice,
their actions on distinct cuffs already commute by the actual cut tree. -/
theorem original_marked_disjoint_physical_twists_commute_of_exists
    (hExist : ∀ (ρ : BorderedWP.MarkedRepresentation P L) (i : Index) (t : ℝ),
      ∃ τ : BorderedWP.MarkedRepresentation P L, BorderedWP.PhysicalTwistRelation D i ρ τ t)
    (hRead : ∀ (ρ τ : BorderedWP.MarkedRepresentation P L) (i : Index) (t : ℝ),
      BorderedWP.PhysicalTwistRelation D i ρ τ t → f i (cl ρ) t = cl τ)
    (i j : Index) (hij : i ≠ j) (x : BorderedWP.MarkedClass P L) (s t : ℝ) :
    f j (f i x s) t = f i (f j x t) s := by
  apply original_marked_disjoint_physical_twists_commute_of_normalized_lifts D f
    _ hExist hRead i j hij x s t
  intro ρ k Q u hQ
  obtain ⟨τ, Q₀, h⟩ := hExist ρ k u
  have hN := original_twist_frame_of_relation D k h
  have hTranslate := actual_twist_translation_eq_of_normalizations Q Q₀ _ hQ.1
    (hQ.2.symm.trans hN.2) u
  refine ⟨τ, ?_⟩
  rcases h with ⟨hS, hOld⟩ | ⟨S, hS, hOld⟩
  · refine Or.inl ⟨hS, hQ, hOld.2.1, fun v => ?_⟩
    simpa only [hTranslate] using hOld.2.2 v
  · refine Or.inr ⟨S, hS, hQ, hOld.2.1, ?_⟩
    simpa only [hTranslate] using hOld.2.2

end DisjointActions

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A₀ : AmbientRealization H}
  {hc : CompleteAmbient A₀} {SB : SourceBundle A₀ hc}

/-- The two literal original physical twist actions on distinct cuffs
commute for their independently specified real times. -/
theorem original_marked_disjoint_physical_twists_commute_native
    (W : ClassicalWPSource SB)
    {g n : ℕ} (st : Stable g n) {L : Fin n → ℝ}
    (D : ReferencePants (W.typeData g n st).reference (W.typeData g n st).referencePeripheral g)
    (f : Fin (pantsDimension g n) → BorderedWP.MarkedClass (W.typeData g n st).referencePeripheral L → ℝ →
      BorderedWP.MarkedClass (W.typeData g n st).referencePeripheral L)
    (hExist : ∀ (rho : BorderedWP.MarkedRepresentation (W.typeData g n st).referencePeripheral L)
        (i : Fin (pantsDimension g n)) (t : ℝ),
      ∃ tau, BorderedWP.PhysicalTwistRelation D i rho tau t)
    (hRead : ∀ (rho tau : BorderedWP.MarkedRepresentation (W.typeData g n st).referencePeripheral L)
        (i : Fin (pantsDimension g n)) (t : ℝ),
      BorderedWP.PhysicalTwistRelation D i rho tau t →
        f i (BorderedWP.toMarkedClass rho) t = BorderedWP.toMarkedClass tau)
    (i j : Fin (pantsDimension g n)) (hij : i ≠ j)
    (x : BorderedWP.MarkedClass (W.typeData g n st).referencePeripheral L) (s t : ℝ) :
    f j (f i x s) t = f i (f j x t) s :=
  original_marked_disjoint_physical_twists_commute_of_exists D f hExist hRead i j hij x s t

/-- The two literal original physical twist actions on distinct cuffs
commute for their independently specified real times. -/
theorem original_marked_disjoint_physical_twists_commute
    (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
    {g n : ℕ} (st : Stable g n) {L : Fin n → ℝ}
    (D : ReferencePants (W.typeData g n st).reference (W.typeData g n st).referencePeripheral g)
    (f : Fin (pantsDimension g n) → BorderedWP.MarkedClass (W.typeData g n st).referencePeripheral L → ℝ →
      BorderedWP.MarkedClass (W.typeData g n st).referencePeripheral L)
    (hExist : ∀ (rho : BorderedWP.MarkedRepresentation (W.typeData g n st).referencePeripheral L)
        (i : Fin (pantsDimension g n)) (t : ℝ),
      ∃ tau, BorderedWP.PhysicalTwistRelation D i rho tau t)
    (hRead : ∀ (rho tau : BorderedWP.MarkedRepresentation (W.typeData g n st).referencePeripheral L)
        (i : Fin (pantsDimension g n)) (t : ℝ),
      BorderedWP.PhysicalTwistRelation D i rho tau t →
        f i (BorderedWP.toMarkedClass rho) t = BorderedWP.toMarkedClass tau)
    (i j : Fin (pantsDimension g n)) (hij : i ≠ j)
    (x : BorderedWP.MarkedClass (W.typeData g n st).referencePeripheral L) (s t : ℝ) :
    f j (f i x s) t = f i (f j x t) s :=
  original_marked_disjoint_physical_twists_commute_native W st D f hExist hRead i j hij x s t

#print axioms original_marked_two_twists_have_tree_words
#print axioms original_marked_disjoint_physical_twists_commute

end WP.V5.BoundaryRelabelProposal
