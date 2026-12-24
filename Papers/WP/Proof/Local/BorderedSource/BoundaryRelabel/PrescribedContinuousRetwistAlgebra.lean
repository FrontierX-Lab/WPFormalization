import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedGraphPhysicalRetwist
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphGeometry
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphCuspSlots

/-! The fixed vertex holonomies and moving physical seam maps generate one
group of continuous functions on the full real twist vector. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.RandomGeometry.PlanarCut GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ)
  (q : Fin D.components → C(Fin r → ℝ, PSL2))

local notation "X" => (Fin r → ℝ)
local notation "M" => C(Fin r → ℝ, PSL2)

private def vertexFamily (c : Fin D.components) : (ρ c).val.hom.range →* M where
  toFun a :=
    ⟨fun t => q c t * (a : PSL2) * (q c t)⁻¹,
      ((q c).continuous.mul continuous_const).mul ((q c).continuous.inv)⟩
  map_one' := ContinuousMap.ext fun t => by simp
  map_mul' a b := ContinuousMap.ext fun t => by
    change q c t * ((a : PSL2) * (b : PSL2)) * (q c t)⁻¹ =
      (q c t * (a : PSL2) * (q c t)⁻¹) * (q c t * (b : PSL2) * (q c t)⁻¹)
    group

private def signedCuff (e : Fin r × Fin 2) : (ρ (D.edgeVertex e)).val.hom.range := by
  let c := D.edgeVertex e
  have he : prescribedCuffDeck W₀ D st x ρ e.1 e.2 ∈ (ρ c).val.hom.range :=
    ⟨(pieceReference W₀ D st c).generator (prescribedCuffSlot D e.1 e.2),rfl⟩
  exact ⟨(prescribedCuffDeck W₀ D st x ρ e.1 e.2) ^ F.sign e.1 e.2,
    Subgroup.zpow_mem _ he _⟩

private def cuffFamily (e : Fin r × Fin 2) : M :=
  vertexFamily q (D.edgeVertex e) (F.signedCuff e)

private def seamMotionFamily (e : Fin r) : M :=
  ⟨fun t => (F.physicalRetwist t).motion e,F.continuous_physicalRetwist_motion e⟩

private def forwardFamily (e : Fin r) : M :=
  q (D.edgeVertex (e,1)) * F.seamMotionFamily e * (q (D.edgeVertex (e,0)))⁻¹

private def directedFamily (s : Fin r × Fin 2) : M :=
  if s.2 = 0 then (F.forwardFamily q s.1)⁻¹ else F.forwardFamily q s.1

private theorem forwardFamily_conj (e : Fin r) :
    F.forwardFamily q e * F.cuffFamily q (e,0) * (F.forwardFamily q e)⁻¹ =
      (F.cuffFamily q (e,1))⁻¹ := by
  ext t
  let p := F.physicalRetwist t
  let a := prescribedCuffDeck W₀ D st x ρ e 0 ^ F.sign e 0
  let b := prescribedCuffDeck W₀ D st x ρ e 1 ^ F.sign e 1
  let q₀ := q (D.edgeVertex (e,0)) t
  let q₁ := q (D.edgeVertex (e,1)) t
  have h := p.period e 1
  have hPeriod : p.motion e * a * (p.motion e)⁻¹ = b⁻¹ := by
    simpa only [p,physicalRetwist,zpow_one,zpow_neg_one, a,b] using h
  change q₁ * p.motion e * q₀⁻¹ * (q₀ * a * q₀⁻¹) * (q₁ * p.motion e * q₀⁻¹)⁻¹ =
    (q₁ * b * q₁⁻¹)⁻¹
  calc
    _ = q₁ * (p.motion e * a * (p.motion e)⁻¹) * q₁⁻¹ := by group
    _ = _ := by rw [hPeriod]; group

private theorem directedFamily_conj (s : Fin r × Fin 2) :
    F.directedFamily q s * F.cuffFamily q (s.1,s.2.rev) * (F.directedFamily q s)⁻¹ =
      (F.cuffFamily q s)⁻¹ := by
  obtain ⟨e,j⟩ := s
  fin_cases j
  · change (F.forwardFamily q e)⁻¹ * F.cuffFamily q (e,1) * ((F.forwardFamily q e)⁻¹)⁻¹ =
      (F.cuffFamily q (e,0))⁻¹
    rw [show F.cuffFamily q (e,1) = ((F.cuffFamily q (e,1))⁻¹)⁻¹ from (inv_inv _).symm,
      ← F.forwardFamily_conj q e]
    group
  · exact F.forwardFamily_conj q e

/-- Word and cuff algebra in the one group of continuous functions.
The cyclic gluing relation holds for all twists at once, with fixed powers. -/
def continuousRetwistAlgebra : GraphSeam.Algebra (Fin D.components) (Fin r × Fin 2) M where
  origin := D.edgeVertex
  reverse e := (e.1,e.2.rev)
  reverse_reverse e := by simp
  group c := (vertexFamily q c).range
  cuff e := Subgroup.zpowers (F.cuffFamily q e)
  cuff_le e := Subgroup.zpowers_le.mpr ⟨F.signedCuff e,rfl⟩
  transition := F.directedFamily q
  transition_reverse e := by
    obtain ⟨e,j⟩ := e
    fin_cases j <;> simp [directedFamily]
  cuff_conjugate e a ha := by
    obtain ⟨m,rfl⟩ := ha
    refine ⟨-m,?_⟩
    change (F.cuffFamily q e) ^ (-m) =
      F.directedFamily q e * (F.cuffFamily q (e.1,e.2.rev)) ^ m * (F.directedFamily q e)⁻¹
    rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply, F.directedFamily_conj, inv_zpow, zpow_neg]

/-- The specified original labelled tree provides the full normalized
marked physical family and retains original deck placements at its baseline. -/
theorem continuousRetwistAlgebra_on_original_labelled_tree
    (T : SimpleGraph (Fin D.components)) (ht : T.IsTree) (label : T.edgeSet → Fin r)
    (hLabel : ∀ e, edgePair D (label e) = e.val) (root : Fin D.components) :
    ∃ q : Fin D.components → M, q root = 1 ∧
      (∀ e s, q (D.edgeVertex (label e,1)) s * (F.physicalRetwist s).motion (label e) =
        q (D.edgeVertex (label e,0)) s) ∧
      (∀ a b, ∃ z : Word (F.continuousRetwistAlgebra q) a b, z.eval = 1) ∧
      ∀ (K : Subgroup PSL2) (s : X), (∀ i, (F.physicalRetwist s).motion i ∈ K) →
        ∀ c, q c s ∈ K := by
  obtain ⟨q,hRoot,hq⟩ := placement_on_original_labelled_tree D T ht label hLabel root (F.seamMotionFamily)
  refine ⟨q,hRoot,fun e s => congrArg (fun f : M => f s) (hq e),?_,?_⟩
  · apply actual_spanning_tree_identity_words_of_group D (F.continuousRetwistAlgebra q)
      (fun _ => rfl) (fun _ => rfl) T ht label hLabel
    intro e j
    have hF : F.forwardFamily q (label e) = 1 := by
      simp only [forwardFamily,hq e,mul_inv_cancel]
    fin_cases j <;> simp [continuousRetwistAlgebra,directedFamily,hF]
  · intro K s hK c
    have hReach := ht.connected.preconnected root c
    rw [SimpleGraph.reachable_iff_reflTransGen] at hReach
    induction hReach with
    | refl =>
        rw [hRoot]
        exact K.one_mem
    | @tail a b _ hab ha =>
        let u : T.edgeSet := ⟨s(a,b),T.mem_edgeSet.mpr hab⟩
        let e := label u
        have hEval := congrArg (fun x : M => x s) (hq u)
        change q (D.edgeVertex (e,1)) s * (F.physicalRetwist s).motion e =
          q (D.edgeVertex (e,0)) s at hEval
        obtain ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ := Sym2.eq_iff.mp (hLabel u)
        · change D.edgeVertex (e,0) = a at h₀
          change D.edgeVertex (e,1) = b at h₁
          have h := K.mul_mem ha (K.inv_mem (hK e))
          rwa [←h₀,←hEval,mul_inv_cancel_right,h₁] at h
        · change D.edgeVertex (e,0) = b at h₀
          change D.edgeVertex (e,1) = a at h₁
          have h := K.mul_mem ha (hK e)
          rwa [←h₁,hEval,h₀] at h

/-- The original spanning tree has identity words as continuous functions.
At any parameter where the seam motions lie in a prescribed subgroup,
its placements also remain in that literal subgroup. -/
theorem exists_continuousRetwistAlgebra_over_labelled_tree
    (hConn : D.ConnectedWithin Finset.univ) (root : Fin D.components) :
    ∃ (q : Fin D.components → M) (T : SimpleGraph (Fin D.components)) (label : T.edgeSet → Fin r),
      T ≤ graph D ∧ T.IsTree ∧ q root = 1 ∧
      (∀ e, edgePair D (label e) = e.val) ∧
      (∀ e s, q (D.edgeVertex (label e,1)) s * (F.physicalRetwist s).motion (label e) =
        q (D.edgeVertex (label e,0)) s) ∧
      (∀ a b, ∃ z : Word (F.continuousRetwistAlgebra q) a b, z.eval = 1) ∧
      ∀ (K : Subgroup PSL2) (s : X), (∀ i, (F.physicalRetwist s).motion i ∈ K) →
        ∀ c, q c s ∈ K := by
  obtain ⟨T,hT,ht,label,_,hLabel,_,_⟩ :=
    labelled_spanning_tree_placement_of_group D hConn root (F.seamMotionFamily)
  obtain ⟨q,hRoot,hTree,hPaths,hLocal⟩ := F.continuousRetwistAlgebra_on_original_labelled_tree T ht label hLabel root
  exact ⟨q,T,label,hT,ht,hRoot,hLabel,hTree,hPaths,hLocal⟩

#print axioms continuousRetwistAlgebra_on_original_labelled_tree

/-- Preserve the actual parent subgroup at the initial parameter while
keeping the same normalized original real-word marking. -/
theorem exists_continuousRetwistAlgebra_tree_local
    (hConn : D.ConnectedWithin Finset.univ) (root : Fin D.components) :
    ∃ q : Fin D.components → M, q root = 1 ∧
      (∀ a b, ∃ z : Word (F.continuousRetwistAlgebra q) a b, z.eval = 1) ∧
      ∀ (K : Subgroup PSL2) (s : X), (∀ i, (F.physicalRetwist s).motion i ∈ K) →
        ∀ c, q c s ∈ K := by
  obtain ⟨q,_,_,_,_,hRoot,_,_,hPaths,hLocal⟩ := F.exists_continuousRetwistAlgebra_over_labelled_tree hConn root
  exact ⟨q,hRoot,hPaths,hLocal⟩

#print axioms exists_continuousRetwistAlgebra_over_labelled_tree

/-- The same fixed labelled spanning tree gives identity placements
simultaneously at all real twists. -/
theorem exists_continuousRetwistAlgebra_tree (hConn : D.ConnectedWithin Finset.univ)
    (root : Fin D.components) :
    ∃ q : Fin D.components → M, q root = 1 ∧
      ∀ a b, ∃ z : Word (F.continuousRetwistAlgebra q) a b, z.eval = 1 := by
  obtain ⟨q,hRoot,hPaths,_⟩ := F.exists_continuousRetwistAlgebra_tree_local hConn root
  exact ⟨q,hRoot,hPaths⟩

#print axioms exists_continuousRetwistAlgebra_tree_local

/-- Evaluation on the original real twist space is a group homomorphism. -/
def continuousRetwistEvaluation (t : X) : M →* PSL2 where
  toFun f := f t
  map_one' := rfl
  map_mul' _ _ := rfl

local notation "A₀" => F.continuousRetwistAlgebra q
local notation "B₀" t:max => (F.physicalRetwist t).nativeAlgebra (fun c => q c t)
local notation "E" t:max => continuousRetwistEvaluation t

private theorem vertexFamily_evaluation_inj (t : X) (c : Fin D.components) :
    Set.InjOn (E t) ((A₀).group c) := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hab
  change q c t * (a : PSL2) * (q c t)⁻¹ = q c t * (b : PSL2) * (q c t)⁻¹ at hab
  have he := (MulAut.conj (q c t)).injective hab
  exact congrArg (vertexFamily q c) (Subtype.ext he)

private theorem vertexFamily_evaluation_map (t : X) (c : Fin D.components) :
    ((A₀).group c).map (E t) = (B₀ t).group c := by
  ext a
  change (∃ f, f ∈ (vertexFamily q c).range ∧ (E t) f = a) ↔
    ∃ b, b ∈ (ρ c).val.hom.range ∧ (MulAut.conj (q c t)) b = a
  constructor
  · rintro ⟨_,⟨b,rfl⟩,he⟩
    exact ⟨b.val,b.property,he⟩
  · rintro ⟨b,hb,he⟩
    exact ⟨_,⟨⟨b,hb⟩,rfl⟩,he⟩

private theorem cuffFamily_evaluation (t : X) (e : Fin r × Fin 2) :
    (E t) (F.cuffFamily q e) = (F.physicalRetwist t).placedDeck (fun c => q c t) e := rfl

private theorem vertexFamily_mem_cuff_iff (t : X) (e : Fin r × Fin 2)
    {f : M} (hf : f ∈ (A₀).group ((A₀).origin e)) :
    (E t) f ∈ (B₀ t).cuff e ↔ f ∈ (A₀).cuff e := by
  constructor
  · rintro ⟨m,hm⟩
    let g := F.cuffFamily q e ^ m
    have hg : g ∈ (A₀).group ((A₀).origin e) :=
      (A₀).cuff_le e ⟨m,rfl⟩
    have h : (E t) g = (E t) f := by
      rw [map_zpow,cuffFamily_evaluation]
      exact hm
    exact (vertexFamily_evaluation_inj F q t _ hg hf h) ▸ ⟨m,rfl⟩
  · rintro ⟨m,rfl⟩
    exact ⟨m,by rw [map_zpow,cuffFamily_evaluation]⟩

private theorem directedFamily_evaluation (t : X) (e : Fin r × Fin 2) :
    (E t) ((A₀).transition e) = (B₀ t).transition e := by
  rcases e with ⟨e,j⟩
  fin_cases j <;> rfl

/-- The same graph generated as continuous maps evaluates onto the full
actual graph subgroup at each twist. -/
theorem continuousRetwist_generated_map (t : X) :
    (GraphSeam.generated (A₀)).map (E t) = GraphSeam.generated (B₀ t) := by
  simp only [GraphSeam.generated,MonoidHom.map_closure]
  congr 1
  ext b
  constructor
  · rintro ⟨a,ha,rfl⟩
    rcases ha with ⟨c,hc⟩ | ⟨e,rfl⟩
    · exact Or.inl ⟨c,vertexFamily_evaluation_map F q t c ▸ ⟨a,hc,rfl⟩⟩
    · exact Or.inr ⟨e,(directedFamily_evaluation F q t e).symm⟩
  · rintro (⟨c,hc⟩ | ⟨e,rfl⟩)
    · rw [← vertexFamily_evaluation_map F q t c] at hc
      obtain ⟨a,ha,rfl⟩ := hc
      exact ⟨a,Or.inl ⟨c,ha⟩,rfl⟩
    · exact ⟨(A₀).transition e,Or.inr ⟨e,rfl⟩,directedFamily_evaluation F q t e⟩

private def continuousRetwistGeometry (t : X) :
    letI := MulAction.compHom ℍ (E t)
    GraphSeam.Geometry (A₀) ℍ := by
  letI := MulAction.compHom ℍ (E t)
  let p := (F.physicalRetwist t).nativeGeometry (fun c => q c t)
  refine {
    interior := p.interior
    exterior := p.exterior
    disjoint_closed := p.disjoint_closed
    preserves := ?_
    crossing := ?_
    precise := ?_ }
  · intro c a z hz
    have hNative : (E t) a.val ∈ (B₀ t).group c :=
      vertexFamily_evaluation_map F q t c ▸ ⟨a.val,a.property,rfl⟩
    exact p.preserves c ⟨(E t) a.val,hNative⟩ z hz
  · intro e z hz
    change (E t) ((A₀).transition e) • z ∈ _
    rw [directedFamily_evaluation]
    exact p.crossing e z hz
  · intro e f he a ha
    have hNative : (E t) a.val ∈ (B₀ t).group ((B₀ t).origin e) :=
      vertexFamily_evaluation_map F q t _ ▸ ⟨a.val,a.property,rfl⟩
    have hAvoid : e ≠ f ∨ (E t) a.val ∉ (B₀ t).cuff e :=
      ha.imp id (fun hb h => hb ((vertexFamily_mem_cuff_iff F q t e a.property).mp h))
    exact p.precise e f he ⟨(E t) a.val,hNative⟩ hAvoid

/-- Evaluation is faithful on the one generated marked group. A kernel
word returns a point in one actual piece, so the native ping-pong theorem
places the word in that fixed vertex group, where evaluation is injective. -/
theorem continuousRetwist_generated_eval_injective
    (root : Fin D.components)
    (hPaths : ∀ a b, ∃ z : Word (A₀) a b, z.eval = 1)
    (t : X) : Set.InjOn (E t) (GraphSeam.generated (A₀)) := by
  let _ := MulAction.compHom ℍ (E t)
  let p := F.continuousRetwistGeometry q t
  have hI : (p.interior root).Nonempty := by
    change ((fun z : ℍ => q root t • z) '' interior (CoreCover.coreDomain (ρ root).val.hom.range)).Nonempty
    exact (ρ root).property.core_interior_nonempty.image _
  obtain ⟨z,hz⟩ := hI
  intro g hg h hh he
  let a := g * h⁻¹
  have ha : a ∈ GraphSeam.generated (A₀) :=
    (GraphSeam.generated (A₀)).mul_mem hg ((GraphSeam.generated (A₀)).inv_mem hh)
  have hEval : (E t) a = 1 := by
    change (E t) (g * h⁻¹) = 1
    rw [map_mul,map_inv,he,mul_inv_cancel]
  have hReturn : a • z ∈ p.interior root := by
    change (E t) a • z ∈ _
    rw [hEval,one_smul]
    exact hz
  have hMem : a ∈ (A₀).group root := (ambient_interior_return p hPaths ha hz hReturn).2
  have hOne : a = 1 := vertexFamily_evaluation_inj F q t root hMem
    ((A₀).group root).one_mem (hEval.trans (map_one (E t)).symm)
  exact mul_inv_eq_one.mp hOne

private def continuousVertexAt (t : X) (c : Fin D.components) (a : (A₀).group c) :
    (B₀ t).group c :=
  ⟨(E t) a.val,vertexFamily_evaluation_map F q t c ▸ ⟨a.val,a.property,rfl⟩⟩

/-- The same labelled graph word at a chosen twist, including its original
directed seams and vertex-group entries. -/
def continuousRetwistWordAt (t : X) : {a b : Fin D.components} →
    Word (A₀) a b → Word (B₀ t) a b
  | _,_,.here c a => .here c (F.continuousVertexAt q t c a)
  | _,_,.step e a w => .step e (F.continuousVertexAt q t (D.edgeVertex e) a)
      (continuousRetwistWordAt t w)

theorem continuousRetwistWordAt_eval (t : X) {a b : Fin D.components} (w : Word (A₀) a b) :
    (F.continuousRetwistWordAt q t w).eval = (E t) w.eval := by
  induction w with
  | here c a => rfl
  | step e a w ih =>
    simp only [continuousRetwistWordAt,Word.eval,continuousVertexAt,map_mul,ih,directedFamily_evaluation]

/-- The exact evaluation group equivalence identifies the one continuous
marked group with the actual developed subgroup at every twist. -/
def continuousRetwistGeneratedEquiv
    (root : Fin D.components)
    (hPaths : ∀ a b, ∃ z : Word (A₀) a b, z.eval = 1)
    (t : X) : GraphSeam.generated (A₀) ≃* GraphSeam.generated (B₀ t) := by
  let H := GraphSeam.generated (A₀)
  let K := GraphSeam.generated (B₀ t)
  have hMap : H.map (E t) = K := F.continuousRetwist_generated_map q t
  let e : H →* K := {
    toFun a := ⟨(E t) a.val,by
      rw [← hMap]
      exact Subgroup.mem_map.mpr ⟨a.val,a.property,rfl⟩⟩
    map_one' := Subtype.ext (map_one (E t))
    map_mul' a b := Subtype.ext (map_mul (E t) a.val b.val)
  }
  have hInj : Function.Injective e := fun a b h =>
    Subtype.ext (F.continuousRetwist_generated_eval_injective q root hPaths t
      a.property b.property (congrArg Subtype.val h))
  have hSur : Function.Surjective e := by
    intro b
    have hb : b.val ∈ H.map (E t) := by rw [hMap]; exact b.property
    obtain ⟨a,ha,he⟩ := Subgroup.mem_map.mp hb
    exact ⟨⟨a,ha⟩,Subtype.ext he⟩
  exact MulEquiv.ofBijective e ⟨hInj,hSur⟩

theorem continuousRetwistGeneratedEquiv_apply
    (root : Fin D.components)
    (hPaths : ∀ a b, ∃ z : Word (A₀) a b, z.eval = 1)
    (t : X) (a : GraphSeam.generated (A₀)) :
    (F.continuousRetwistGeneratedEquiv q root hPaths t a : PSL2) = a.val t := rfl

/-- Each original marked cusp is one element of the very same continuous
group, with its literal transported primitive generator at every twist. -/
def continuousRetwistCusp (j : Fin n) : GraphSeam.generated (A₀) := by
  let c := D.cuspVertex j
  let a : (ρ c).val.hom.range :=
    ⟨prescribedCuspDeck ρ j,(pieceReference W₀ D st c).generator (prescribedCuspSlot D j),rfl⟩
  let b := vertexFamily q c a
  exact ⟨b,Subgroup.subset_closure (Or.inl ⟨c,a,rfl⟩)⟩

theorem continuousRetwistCusp_apply (j : Fin n) (t : X) :
    (F.continuousRetwistCusp q j).val t =
      placedCuspDeck (ρ := ρ) (fun c => q c t) j := rfl

#print axioms continuousRetwistAlgebra
#print axioms exists_continuousRetwistAlgebra_tree
#print axioms continuousRetwist_generated_map
#print axioms continuousRetwist_generated_eval_injective
#print axioms continuousRetwistWordAt_eval
#print axioms continuousRetwistGeneratedEquiv
#print axioms continuousRetwistGeneratedEquiv_apply
#print axioms continuousRetwistCusp_apply

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
