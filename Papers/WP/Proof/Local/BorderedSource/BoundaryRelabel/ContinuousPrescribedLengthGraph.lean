import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphGeometry
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedContinuousRetwistAlgebra

/-! Simultaneous variation of the actual vertex lengths and seam phases
keeps one original graph of groups in continuous projective holonomies. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CoreCover WP.RandomGeometry.PlanarCut GraphSeam

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {A : HyperbolicCurveGeometry.{u, v, w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X]
  {x : X → PositiveLengths r}
  {ρ : ∀ t c, PieceRepresentation W₀ D st (x t).val c}
  {τ : X → Fin r → ℝ}
  (F : ∀ t, PrescribedGraphFrames W₀ D st (x t) (ρ t) (τ t))

local notation "M" => C(X, PSL2)
local notation "V[" e "]" => D.edgeVertex e
local notation "K[" c "]" => Deck (W₀.typeData (D.genus c) (D.boundaryCount c) (st c)).reference.val

/-- The same original vertex deck acts by actual continuous entries in the
shared graph frame, including when its physical boundary lengths vary. -/
def continuousPrescribedVertex
    (hρ : ∀ c (a : K[c]), Continuous fun t => (ρ t c).val.hom a)
    (q : Fin D.components → M) (c : Fin D.components) : K[c] →* M where
  toFun a := ⟨fun t => q c t * (ρ t c).val.hom a * (q c t)⁻¹,
    ((q c).continuous.mul (hρ c a)).mul (q c).continuous.inv⟩
  map_one' := ContinuousMap.ext fun t => by simp
  map_mul' a b := ContinuousMap.ext fun t => by
    change q c t * (ρ t c).val.hom (a*b) * (q c t)⁻¹ =
      (q c t * (ρ t c).val.hom a * (q c t)⁻¹) *
      (q c t * (ρ t c).val.hom b * (q c t)⁻¹)
    rw [map_mul]
    group

private def continuousPrescribedSideWord (σ : Fin r × Fin 2 → ℤ) (e : Fin r × Fin 2) :
    K[V[e]] :=
  ((pieceReference W₀ D st V[e]).generator (prescribedCuffSlot D e.1 e.2)) ^ σ e

private def continuousPrescribedMotion
    (hF : ∀ e, Continuous fun t => (F t).motion e) (e : Fin r) : M :=
  ⟨fun t => (F t).motion e,hF e⟩

private def continuousPrescribedForward
    (hF : ∀ e, Continuous fun t => (F t).motion e)
    (q : Fin D.components → M) (e : Fin r) : M :=
  q (V[(e,1)]) * continuousPrescribedMotion F hF e * (q (V[(e,0)]))⁻¹

variable (hρ : ∀ c (a : Deck (W₀.typeData (D.genus c) (D.boundaryCount c) (st c)).reference.val),
    Continuous fun t => (ρ t c).val.hom a)
  (hF : ∀ e, Continuous fun t => (F t).motion e)
  (σ : Fin r × Fin 2 → ℤ) (hσ : ∀ t e, (F t).sign e.1 e.2 = σ e)
  (q : Fin D.components → C(X, PSL2))

local notation "U[" c "]" => continuousPrescribedVertex hρ q c
private def continuousPrescribedCuff (e : Fin r × Fin 2) : M :=
  continuousPrescribedVertex hρ q (D.edgeVertex e)
    (continuousPrescribedSideWord (W₀ := W₀) (st := st) σ e)

local notation "C[" e "]" => continuousPrescribedCuff hρ σ q e
local notation "Q[" t "]" => (fun c => q c t)

include hσ in
private theorem continuousPrescribedCuff_apply (t : X) (e : Fin r × Fin 2) :
    C[e] t = (F t).placedDeck Q[t] e := by
  change q (V[e]) t * (ρ t (V[e])).val.hom
    (((pieceReference W₀ D st V[e]).generator (prescribedCuffSlot D e.1 e.2)) ^ σ e) *
    (q (V[e]) t)⁻¹ = _
  rw [map_zpow, ← hσ t e]
  rfl

private def continuousPrescribedDirected (e : Fin r × Fin 2) : M :=
  if e.2 = 0 then (continuousPrescribedForward F hF q e.1)⁻¹
  else continuousPrescribedForward F hF q e.1

private theorem continuousPrescribedDirected_apply (t : X) (e : Fin r × Fin 2) :
    continuousPrescribedDirected F hF q e t = (F t).directed Q[t] e := by
  obtain ⟨e,j⟩ := e
  fin_cases j <;> rfl

include hσ in
/-- These are the original cyclic gluing relations, with the same marked
primitive powers at every parameter of the varying length family. -/
def continuousPrescribedLengthAlgebra : GraphSeam.Algebra (Fin D.components) (Fin r × Fin 2) M where
  origin := D.edgeVertex
  reverse e := (e.1,e.2.rev)
  reverse_reverse e := by simp
  group c := (U[c]).range
  cuff e := Subgroup.zpowers C[e]
  cuff_le e := Subgroup.zpowers_le.mpr ⟨_,rfl⟩
  transition := continuousPrescribedDirected F hF q
  transition_reverse e := by
    obtain ⟨e,j⟩ := e
    fin_cases j <;> simp [continuousPrescribedDirected]
  cuff_conjugate e f hf := by
    obtain ⟨m,rfl⟩ := hf
    refine ⟨-m,ContinuousMap.ext fun t => ?_⟩
    change (C[e] t)^(-m) = continuousPrescribedDirected F hF q e t *
      (C[(e.1,e.2.rev)] t)^m * (continuousPrescribedDirected F hF q e t)⁻¹
    rw [continuousPrescribedCuff_apply F hρ σ hσ q,continuousPrescribedCuff_apply F hρ σ hσ q,
      continuousPrescribedDirected_apply]
    change (F t).placedDeck Q[t] e ^ (-m) =
      MulAut.conj ((F t).directed Q[t] e) ((F t).placedDeck Q[t] (e.1,e.2.rev) ^ m)
    rw [map_zpow,MulAut.conj_apply,(F t).native_directed_conjugate_cuff,inv_zpow,zpow_neg]

/-- A single labelled spanning tree fixes the real moving placements at
every length and gives identity-valued paths between all original vertices. -/
theorem exists_continuous_prescribed_length_placement
    (hConn : D.ConnectedWithin Finset.univ) (root : Fin D.components) :
    ∃ (q : Fin D.components → M) (T : SimpleGraph (Fin D.components)) (label : T.edgeSet → Fin r),
      T ≤ graph D ∧ T.IsTree ∧ q root = 1 ∧
      (∀ e, edgePair D (label e) = e.val) ∧
      (∀ e t, q (V[(label e,1)]) t * (F t).motion (label e) = q (V[(label e,0)]) t) ∧
      ∀ a b, ∃ w : Word (continuousPrescribedLengthAlgebra F hρ hF σ hσ q) a b, w.eval = 1 := by
  obtain ⟨T,hT,hTree,label,q,hLabel,hRoot,hSew⟩ :=
    labelled_spanning_tree_placement_of_group D hConn root (continuousPrescribedMotion F hF)
  refine ⟨q,T,label,hT,hTree,hRoot,hLabel,fun e t => congrArg (fun f : M => f t) (hSew e),?_⟩
  apply actual_spanning_tree_identity_words_of_group D
    (continuousPrescribedLengthAlgebra F hρ hF σ hσ q) (fun _ => rfl) (fun _ => rfl)
    T hTree label hLabel
  intro e j
  have hForward : continuousPrescribedForward F hF q (label e) = 1 := by
    simp only [continuousPrescribedForward,hSew e,mul_inv_cancel]
  fin_cases j <;> simp [continuousPrescribedLengthAlgebra,continuousPrescribedDirected,hForward]

/-- Evaluation specializes the same marked matrix-valued word. -/
private def graphEvaluation (t : X) : M →* PSL2 where
  toFun f := f t
  map_one' := rfl
  map_mul' _ _ := rfl

local notation "A₀" => continuousPrescribedLengthAlgebra F hρ hF σ hσ q
local notation "B₀" t:max => (F t).nativeAlgebra (fun c => q c t)
local notation "E" t:max => graphEvaluation t

private theorem continuousPrescribed_vertex_evaluation_inj (t : X) (c : Fin D.components) :
    Set.InjOn (E t) ((A₀).group c) := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hab
  change q c t * (ρ t c).val.hom a * (q c t)⁻¹ =
    q c t * (ρ t c).val.hom b * (q c t)⁻¹ at hab
  exact congrArg (U[c]) ((ρ t c).property.faithful ((MulAut.conj (q c t)).injective hab))

private theorem continuousPrescribed_vertex_evaluation_map (t : X) (c : Fin D.components) :
    ((A₀).group c).map (E t) = (B₀ t).group c := by
  ext a
  change (∃ f, f ∈ (U[c]).range ∧ (E t) f = a) ↔
    ∃ b, b ∈ (ρ t c).val.hom.range ∧ (MulAut.conj (q c t)) b = a
  constructor
  · rintro ⟨_,⟨d,rfl⟩,ha⟩
    exact ⟨_,⟨d,rfl⟩,ha⟩
  · rintro ⟨_,⟨d,rfl⟩,ha⟩
    exact ⟨_,⟨d,rfl⟩,ha⟩

private theorem continuousPrescribed_evaluation_mem_cuff (t : X) (e : Fin r × Fin 2)
    (f : M) (hf : f ∈ (A₀).group ((A₀).origin e)) :
    (E t) f ∈ (B₀ t).cuff e ↔ f ∈ (A₀).cuff e := by
  constructor
  · rintro ⟨m,hm⟩
    let g := (continuousPrescribedCuff hρ σ q e)^m
    have hg : g ∈ (A₀).group ((A₀).origin e) := (A₀).cuff_le e ⟨m,rfl⟩
    have he : (E t) g = (E t) f := by
      dsimp only [g]
      rw [map_zpow]
      change (continuousPrescribedCuff hρ σ q e t)^m = _
      rwa [continuousPrescribedCuff_apply F hρ σ hσ q]
    exact ⟨m,continuousPrescribed_vertex_evaluation_inj F hρ hF σ hσ q t _ hg hf he⟩
  · rintro ⟨m,rfl⟩
    refine ⟨m,?_⟩
    change (F t).placedDeck (fun c => q c t) e ^ m = (E t) ((continuousPrescribedCuff hρ σ q e)^m)
    rw [map_zpow]
    change _ = (continuousPrescribedCuff hρ σ q e t)^m
    rw [continuousPrescribedCuff_apply F hρ σ hσ q]

/-- The single continuous graph evaluates onto the entire actual
pointwise prescribed graph, with the literal named seam generators. -/
theorem continuous_prescribed_length_graph_evaluation_map (t : X) :
    (generated (A₀)).map (E t) = generated (B₀ t) := by
  simp only [generated,MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨a,ha,rfl⟩
    rcases ha with ⟨c,hc⟩ | ⟨e,rfl⟩
    · exact Or.inl ⟨c,continuousPrescribed_vertex_evaluation_map F hρ hF σ hσ q t c ▸ ⟨a,hc,rfl⟩⟩
    · exact Or.inr ⟨e,(continuousPrescribedDirected_apply F hF q t e).symm⟩
  · rintro (⟨c,hc⟩ | ⟨e,rfl⟩)
    · rw [← continuousPrescribed_vertex_evaluation_map F hρ hF σ hσ q t c] at hc
      obtain ⟨a,ha,rfl⟩ := hc
      exact ⟨a,Or.inl ⟨c,ha⟩,rfl⟩
    · exact ⟨(A₀).transition e,Or.inr ⟨e,rfl⟩,continuousPrescribedDirected_apply F hF q t e⟩

private def continuousPrescribedLengthGeometry (t : X) :
    letI := MulAction.compHom ℍ (E t)
    GraphSeam.Geometry (A₀) ℍ := by
  letI := MulAction.compHom ℍ (E t)
  let p := (F t).nativeGeometry (fun c => q c t)
  refine {
    interior := p.interior
    exterior := p.exterior
    disjoint_closed := p.disjoint_closed
    preserves := ?_
    crossing := ?_
    precise := ?_ }
  · intro c a z hz
    have ha : (E t) a.val ∈ (B₀ t).group c :=
      continuousPrescribed_vertex_evaluation_map F hρ hF σ hσ q t c ▸ ⟨a.val,a.property,rfl⟩
    exact p.preserves c ⟨(E t) a.val,ha⟩ z hz
  · intro e z hz
    change continuousPrescribedDirected F hF q e t • z ∈ _
    rw [continuousPrescribedDirected_apply]
    exact p.crossing e z hz
  · intro e f he a ha
    have hNative : (E t) a.val ∈ (B₀ t).group ((B₀ t).origin e) :=
      continuousPrescribed_vertex_evaluation_map F hρ hF σ hσ q t _ ▸ ⟨a.val,a.property,rfl⟩
    have hAvoid : e ≠ f ∨ (E t) a.val ∉ (B₀ t).cuff e :=
      ha.imp id (fun hb h => hb ((continuousPrescribed_evaluation_mem_cuff F hρ hF σ hσ q t e _
        a.property).mp h))
    exact p.precise e f he ⟨(E t) a.val,hNative⟩ hAvoid

/-- The exact geometric interior-return lemma forces any word in the
evaluation kernel into an original vertex deck, where evaluation is faithful. -/
theorem continuous_prescribed_length_graph_evaluation_inj (root : Fin D.components)
    (hPaths : ∀ a b, ∃ z : Word (A₀) a b, z.eval = 1) (t : X) :
    Set.InjOn (E t) (generated (A₀)) := by
  let _ := MulAction.compHom ℍ (E t)
  let p := continuousPrescribedLengthGeometry F hρ hF σ hσ q t
  have hI : (p.interior root).Nonempty := by
    change ((fun z : ℍ => q root t • z) '' interior (coreDomain (ρ t root).val.hom.range)).Nonempty
    exact (ρ t root).property.core_interior_nonempty.image _
  obtain ⟨z,hz⟩ := hI
  intro g hg h hh he
  let a := g * h⁻¹
  have ha : a ∈ generated (A₀) := (generated (A₀)).mul_mem hg ((generated (A₀)).inv_mem hh)
  have hEval : (E t) a = 1 := by
    change (E t) (g * h⁻¹) = 1
    rw [map_mul,map_inv,he,mul_inv_cancel]
  have hRet : a • z ∈ p.interior root := by
    change (E t) a • z ∈ _
    rw [hEval,one_smul]
    exact hz
  have hMem : a ∈ (A₀).group root := (ambient_interior_return p hPaths ha hz hRet).2
  exact mul_inv_eq_one.mp (continuousPrescribed_vertex_evaluation_inj F hρ hF σ hσ q t root
    hMem ((A₀).group root).one_mem (hEval.trans (map_one (E t)).symm))

/-- Evaluation identifies the one continuous marked group with the full
geometric graph subgroup at every parameter, including the based generators. -/
def continuousPrescribedLengthEquiv (root : Fin D.components)
    (hPaths : ∀ a b, ∃ z : Word (A₀) a b, z.eval = 1) (t : X) :
    generated (A₀) ≃* generated (B₀ t) := by
  have hMap := continuous_prescribed_length_graph_evaluation_map F hρ hF σ hσ q t
  let e : generated (A₀) →* generated (B₀ t) :=
    { toFun := fun a => ⟨(E t) a.val,hMap ▸ ⟨a.val,a.property,rfl⟩⟩
      map_one' := Subtype.ext (map_one (E t))
      map_mul' a b := Subtype.ext (map_mul (E t) a.val b.val) }
  have hInj : Function.Injective e := fun a b hab =>
    Subtype.ext (continuous_prescribed_length_graph_evaluation_inj F hρ hF σ hσ q root hPaths t
      a.property b.property (congrArg Subtype.val hab))
  have hSurj : Function.Surjective e := by
    intro b
    have hb : b.val ∈ (generated (A₀)).map (E t) := by
      rw [hMap]
      exact b.property
    obtain ⟨a,ha,hab⟩ := Subgroup.mem_map.mp hb
    exact ⟨⟨a,ha⟩,Subtype.ext hab⟩
  exact MulEquiv.ofBijective e ⟨hInj,hSurj⟩

/-- Any exact original based identification at one reference parameter
evaluates to the same marked words in every geometric sewing. -/
def continuousPrescribedLengthRepresentation (R : CofiniteSurfaceGroup) (root : Fin D.components)
    (hPaths : ∀ a b, ∃ z : Word (A₀) a b, z.eval = 1) (t₀ : X)
    (e : Deck R.val ≃* generated (B₀ t₀)) (t : X) : Representation R :=
  ⟨(E t).comp ((generated (A₀)).subtype.comp
    ((continuousPrescribedLengthEquiv F hρ hF σ hσ q root hPaths t₀).symm.toMonoidHom.comp
      e.toMonoidHom))⟩

/-- Every original deck word in the varying length sewing is a continuous
literal projective matrix coefficient of the single represented graph. -/
theorem continuous_prescribed_length_representation_word
    (R : CofiniteSurfaceGroup) (root : Fin D.components)
    (hPaths : ∀ a b, ∃ z : Word (A₀) a b, z.eval = 1) (t₀ : X)
    (e : Deck R.val ≃* generated (B₀ t₀)) (d : Deck R.val) :
    Continuous fun t => (continuousPrescribedLengthRepresentation F hρ hF σ hσ q
      R root hPaths t₀ e t).hom d :=
  ((continuousPrescribedLengthEquiv F hρ hF σ hσ q root hPaths t₀).symm (e d)).val.continuous

private def continuousPrescribedVertexAt (t : X) (c : Fin D.components)
    (a : (A₀).group c) : (B₀ t).group c :=
  ⟨(E t) a.val,
    continuousPrescribed_vertex_evaluation_map F hρ hF σ hσ q t c ▸ ⟨a.val,a.property,rfl⟩⟩

/-- Evaluation preserves each original vertex contribution and every
individual directed seam in the geometric graph word. -/
def continuousPrescribedLengthWordAt (t : X) :
    {a b : Fin D.components} → Word (A₀) a b → Word (B₀ t) a b
  | _,_,.here c a => .here c (continuousPrescribedVertexAt F hρ hF σ hσ q t c a)
  | _,_,.step e a w => .step e (continuousPrescribedVertexAt F hρ hF σ hσ q t (D.edgeVertex e) a)
      (continuousPrescribedLengthWordAt t w)

theorem continuousPrescribedLengthWordAt_eval (t : X) {a b : Fin D.components}
    (w : Word (A₀) a b) :
    (continuousPrescribedLengthWordAt F hρ hF σ hσ q t w).eval = (E t) w.eval := by
  induction w with
  | here c a => rfl
  | step e a w ih =>
    simp only [continuousPrescribedLengthWordAt,Word.eval,continuousPrescribedVertexAt,map_mul,ih]
    change _ * (F t).directed (fun c => q c t) e * _ =
      _ * continuousPrescribedDirected F hF q e t * _
    rw [continuousPrescribedDirected_apply]

/-- The normalized graph routes evaluate to actual identity routes at
each continuously prescribed geometric tuple. -/
theorem continuous_prescribed_length_identity_paths
    (hPaths : ∀ a b, ∃ z : Word (A₀) a b, z.eval = 1) (t : X)
    (a b : Fin D.components) : ∃ w : Word (B₀ t) a b, w.eval = 1 := by
  obtain ⟨w,hw⟩ := hPaths a b
  exact ⟨continuousPrescribedLengthWordAt F hρ hF σ hσ q t w, by
    rw [continuousPrescribedLengthWordAt_eval,hw,map_one]⟩

/-- All original deck words move continuously in the given base marking,
and their range remains exactly the same actual developed subgroup. -/
theorem continuous_prescribed_length_representation_exact_range
    (R : CofiniteSurfaceGroup) (root : Fin D.components)
    (hPaths : ∀ a b, ∃ z : Word (A₀) a b, z.eval = 1) (t₀ : X)
    (e : Deck R.val ≃* generated (B₀ t₀)) (t : X) :
    let f := (continuousPrescribedLengthRepresentation F hρ hF σ hσ q R root hPaths t₀ e t).hom
    Function.Injective f ∧ f.range = generated (B₀ t) := by
  let a := e.trans (continuousPrescribedLengthEquiv F hρ hF σ hσ q root hPaths t₀).symm
  let b := continuousPrescribedLengthEquiv F hρ hF σ hσ q root hPaths t
  let c := a.trans b
  refine ⟨fun d g h => c.injective (Subtype.ext h), ?_⟩
  ext k
  change (∃ d : Deck R.val, (c d : PSL2) = k) ↔ k ∈ generated (B₀ t)
  constructor
  · rintro ⟨d,rfl⟩
    exact (c d).property
  · intro hk
    obtain ⟨d,hd⟩ := c.surjective ⟨k,hk⟩
    exact ⟨d,congrArg Subtype.val hd⟩

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
