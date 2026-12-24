import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginOriginalDevelopingAtlas
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCGeometrySource

/-! The exact decoded BC atlas has the original marked deck group after
its single root frame change. Each retained original cusp matches its
literal decoded folded vertex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicMargulis
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.SideDevelopment

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Null" => ActualOriginNullFanCell S i
local notation "Side" => ActualOriginQuotientDirectedSide S i

private abbrev finiteAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  OrbitSurface.area Γ univ ≠ ⊤

private abbrev genusZeroAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  (OrbitSurface.area Γ univ).toReal = 2 * Real.pi * ((n : ℝ) - 2)

local notation "FiniteArea" => finiteAreaProp S
local notation "GenusZeroArea" => genusZeroAreaProp S

private theorem original_decoded_leaf_iff_retained
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    let E := actualOriginDecodedVertexEquiv S i hn hf hArea h root
    ∀ v : Vertex (.inl t.val), IsLeaf (.inl t.val) v ↔ ∃ u : Null, E v = (.inr u : Cell) := by
  intro t E v
  have hv := actual_origin_decoded_vertex_angles_eq_physical S i hn hf hArea h root v
  change vertexAngles (.inl t.val) v =
    match E v with
    | .inl u => some (actualOriginPositiveCellAngles S i u
        (actualOriginParentSide S i hn hf hArea h root u))
    | .inr _ => none at hv
  unfold IsLeaf
  rw [hv]
  cases hE : E v <;> simp

private theorem actual_original_decoded_fold_generator
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null)
    (p : Cell → Γ) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    let E := actualOriginDecodedVertexEquiv S i hn hf hArea h root
    let k := actualOriginDecodedIncomingSide S i hn hf hArea h root
    let C := actualOriginDevelopingRootChange S i root
    ∀ (D : DevelopingAtlas (.inl t.val)),
      (∀ v, D.chart v =
        C * QuotientGroup.mk ((p (E v) : SL(2, ℝ)) *
          actualOriginCyclicCornerFrame S i (E v) (k (E v)))) →
      ∀ (u : Null),
        foldGenerator D (E.symm (.inr u)) =
          C * (QuotientGroup.mk ((p (.inr u) * S.atlas.generator (S.labels u.1) *
            (p (.inr u))⁻¹ : Γ).val) : PSL2) * C⁻¹ := by
  intro t E k C D hD u
  let v := E.symm (.inr u)
  let Q := actualOriginCyclicCornerFrame S i (.inr u) 0
  let f := S.atlas.generator (S.labels u.1)
  let P := p (.inr u)
  let m (U : SL(2, ℝ)) := (QuotientGroup.mk U : PSL2)
  have hChart : D.chart v = C * m ((P : SL(2, ℝ))*Q) := by
    rw [hD]
    change C * m ((p (E (E.symm (.inr u))) : SL(2, ℝ)) *
      actualOriginCyclicCornerFrame S i (E (E.symm (.inr u))) (k (E (E.symm (.inr u))))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hF : m (Q⁻¹ * (f : SL(2, ℝ)) * Q) = leafTranslation :=
    actual_origin_folded_primitive_psl_readout S i h u
  change D.chart v * leafTranslation * (D.chart v)⁻¹ =
    C * m ((P*f*P⁻¹ : Γ).val) * C⁻¹
  rw [hChart,←hF]
  simp only [m,Subgroup.coe_mul,Subgroup.coe_inv,QuotientGroup.mk_mul,QuotientGroup.mk_inv]
  group

set_option maxHeartbeats 1500000 in
-- The set of literal fold generators is carried through the original faithful SL lift.
/-- Every actual original genus-zero generic fan is reconstructed by its
decoded strict finite BC tree, with the precise original PSL deck group and
the literal retained cusp fold generators. -/
theorem actual_origin_decoded_holonomy_eq_original_deck
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    let E := actualOriginDecodedVertexEquiv S i hn hf hArea h root
    let C := actualOriginDevelopingRootChange S i root
    ∀ D : DevelopingAtlas (.inl t.val),
      holonomyGroup D = Δ.val.group.map (MulAut.conj C).toMonoidHom ∧
      ∀ u : Null, ∃ g : Deck Δ,
        foldGenerator D (E.symm (.inr u)) =
          C * ((g : PSL2) * (S.peripheral.generator u.1 : PSL2) * (g : PSL2)⁻¹) * C⁻¹ := by
  intro t E C D
  let f (u : Null) := S.atlas.generator (S.labels u.1)
  let R : Cell := .inr root
  obtain ⟨p,hRoot,hGauge,hGenerate⟩ :=
    actual_origin_transported_retained_folds_generate S i hn hf hArea h R
  let F (u : Null) := p (.inr u) * f u * (p (.inr u))⁻¹
  obtain ⟨D',hD'⟩ := actual_origin_original_developing_atlas S i hn hf hArea h root p hRoot hGauge
  have hDF (u : Null) : foldGenerator D (E.symm (.inr u)) =
      C * (QuotientGroup.mk (F u : SL(2, ℝ)) : PSL2) * C⁻¹ := by
    rw [actual_foldGenerator_unique D D']
    exact actual_original_decoded_fold_generator S i hn hf hArea h root p D' hD' u
  let P := (Δ.val.group.subtype.comp S.lift.equivalence.toMonoidHom)
  let M := (MulAut.conj C).toMonoidHom.comp P
  have hProj (g : Γ) : M g = C * (QuotientGroup.mk (g : SL(2, ℝ)) : PSL2) * C⁻¹ := by
    change C * (S.lift.equivalence g : PSL2) * C⁻¹ = _
    rw [S.lift.projects]
  have hEq : {g : PSL2 | ∃ v : Vertex (.inl t.val), IsLeaf (.inl t.val) v ∧
        g = foldGenerator D v} = M '' range F := by
    ext g
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨u,hu⟩ := (original_decoded_leaf_iff_retained S i hn hf hArea h root v).mp hv
      have he : v = E.symm (.inr u) := by rw [←hu,Equiv.symm_apply_apply]
      rw [he,hDF]
      exact ⟨F u,⟨u,rfl⟩,hProj _⟩
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      refine ⟨E.symm (.inr u),?_,(hProj _).trans (hDF u).symm⟩
      apply (original_decoded_leaf_iff_retained S i hn hf hArea h root _).mpr
      exact ⟨u,Equiv.apply_symm_apply E (.inr u)⟩
  constructor
  · have hP : P.range = Δ.val.group := by
      ext g
      constructor
      · rintro ⟨a,rfl⟩
        exact (S.lift.equivalence a).property
      · intro hg
        refine ⟨S.lift.equivalence.symm ⟨g,hg⟩,?_⟩
        change (S.lift.equivalence (S.lift.equivalence.symm ⟨g,hg⟩) : PSL2) = g
        rw [MulEquiv.apply_symm_apply]
    unfold holonomyGroup
    rw [hEq,←MonoidHom.map_closure,show Subgroup.closure (range F) = ⊤ from hGenerate,
      Subgroup.map_top]
    change ((MulAut.conj C).toMonoidHom.comp P).range = _
    rw [MonoidHom.range_comp,hP]
  · intro u
    let g := S.lift.equivalence (p (.inr u))
    refine ⟨g,?_⟩
    rw [hDF]
    have hF' : (QuotientGroup.mk (F u : SL(2, ℝ)) : PSL2) =
        (g : PSL2) * (S.peripheral.generator u.1 : PSL2) * (g : PSL2)⁻¹ := by
      simp only [F,f,g,Subgroup.coe_mul,Subgroup.coe_inv,QuotientGroup.mk_mul,
        QuotientGroup.mk_inv,S.lift.projects,←S.generator_eq]
    rw [hF']

/-- The fixed actual finite BC realization of the decoded strict tree
realizes the original deck group up to the explicit root-chart conjugacy. -/
theorem actual_origin_decoded_finite_realization_group
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    let C := actualOriginDevelopingRootChange S i root
    ∀ R : FiniteRealization t.val,
      (actualGroup R.geometry.atlas R.geometry.holonomy).val.group =
        Δ.val.group.map (MulAut.conj C).toMonoidHom := by
  intro t C R
  exact (actual_origin_decoded_holonomy_eq_original_deck S i hn hf hArea h root R.geometry.atlas).1

end WP.V5.Brownian.BC
