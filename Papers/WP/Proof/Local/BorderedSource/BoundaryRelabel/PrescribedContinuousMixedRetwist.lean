import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ContinuousNativeCutStabilizer
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedContinuousCofiniteRetwist

/-! Removing any designated subset of geometric sewing waists preserves
one and the same marked subgroup over all real twist parameters. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.CutTree WP.V5.Local.CutNielsen
open WP.V5.Local.CosetUnfolding WP.V5.GenuineChildCut WP.V5.Local.BasedCarrier
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

local notation "X" => (Fin r → ℝ)

variable (F : PrescribedGraphFrames W₀ D st x ρ τ)

include F in
/-- The relative marked monodromy of the literal previous pieces restricts
to one fixed subgroup when only the designated actual sewing axes are cut.
This covers cutting off auxiliary pants to retain the native mixed core. -/
theorem exists_continuous_mixed_retwist_holonomy
    (hConn : D.ConnectedWithin Finset.univ) (root : Fin D.components)
    {k : ℕ} (I : Fin k ↪ Fin r) :
    ∃ (Γ₀ : CofiniteSurfaceGroup) (hol : X → Representation Γ₀)
      (Γ : X → CofiniteSurfaceGroup) (cut : ∀ t, Fin r → PSLAxis (Γ t).val)
      (v : ∀ t, Vertex (Γ t).val (cut t ∘ I)) (K : Subgroup (Deck Γ₀.val)),
      Continuous hol ∧ (∀ b : Deck Γ₀.val, (hol 0).hom b = b.val) ∧
      ∀ t : X, Function.Injective (hol t).hom ∧
        (hol t).hom.range = Deck (Γ t).val ∧
        IsSimpleCut (Γ t).val (cut t) ∧ (∀ i, (cut t i).period = x.val i) ∧
        ((hol t).hom.comp K.subtype).range = Deck (componentSurface (Γ t).val (cut t ∘ I) (v t)) := by
  classical
  obtain ⟨q,Γ₀,P₀,hol,hCont,hBase,hFamily⟩ := F.exists_continuous_cofinite_retwist hConn root
  choose Γ cut Y P hDeck hSimple hCut hY hCp using fun t => (hFamily t).2
  let χ (t : X) := cut t ∘ I
  let Q (t : X) (i : Fin k) : PSL2 :=
    q (D.edgeVertex (I i,1)) t * project (F.frame (I i) 1)
  have hQ (i : Fin k) : Continuous fun t => Q t i :=
    (q (D.edgeVertex (I i,1))).continuous.mul continuous_const
  have hAxis (t : X) (i : Fin k) : range (χ t i).axis = range (fun z : ℝ => Q t i • axis z) := by
    change range (cut t (I i)).axis = _
    rw [(hCut t (I i)).2]
    change (fun z : ℍ => q (D.edgeVertex (I i,1)) t • z) '' range (conjugateAxis (F.frame (I i) 1)) = _
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun t' =>
      (mul_smul (q (D.edgeVertex (I i,1)) t) (project (F.frame (I i) 1)) (axis t')).symm)
  have hEval (b : Deck Γ₀.val) : Continuous (fun t => (hol t).hom b) := by
    have hD : Continuous (fun p : Representation Γ₀ => (p.hom : Deck Γ₀.val → PSL2)) :=
      continuous_induced_dom
    exact ((continuous_apply b).comp hD).comp hCont
  let h (b : Deck Γ₀.val) : C(Fin r → ℝ,PSL2) := ⟨fun t => (hol t).hom b,hEval b⟩
  have hH (t : X) : range (fun b => h b t) = Deck (Γ t).val := congrArg SetLike.coe (hDeck t)
  obtain ⟨z₀,hz₀⟩ := (ρ root).property.core_interior_nonempty
  let z (t : X) : ℍ := q root t • z₀
  have hz : Continuous z := (q root).continuous.smul continuous_const
  have hOpen (t : X) : z t ∈ CutTree.cutOpen (Γ t).val (χ t) := by
    have hRegion : z t ∈ componentRegion (Γ t).val (cut t) (Y t root) := by
      rw [(hY t root).1]
      exact ⟨z₀,hz₀,rfl⟩
    have hFull : z t ∈ CutTree.cutOpen (Γ t).val (cut t) := hRegion.1
    intro hMem
    apply hFull
    obtain ⟨i,hi⟩ := mem_iUnion.mp hMem
    exact mem_iUnion.mpr ⟨I i,hi⟩
  let v (t : X) : Vertex (Γ t).val (χ t) := ConnectedComponents.mk ⟨z t,hOpen t⟩
  let K := (Deck (componentSurface (Γ 0).val (χ 0) (v 0))).comap (hol 0).hom
  have hMember (t : X) (b : Deck Γ₀.val) :
      b ∈ K ↔ (hol t).hom b ∈ Deck (componentSurface (Γ t).val (χ t) (v t)) :=
    continuous_framed_cut_stabilizer_preimage (fun t => (Γ t).val) χ Q hQ hAxis h hH z hz hOpen 0 t b
  refine ⟨Γ₀,hol,Γ,cut,v,K,hCont,hBase,fun t =>
    ⟨(hFamily t).1,hDeck t,hSimple t,fun i => (hCut t i).1,?_⟩⟩
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact (hMember t b.val).mp b.property
  · intro ha
    have haΓ : a ∈ Deck (Γ t).val :=
      subgroupPSL_le (Γ t).val (componentStabilizer (Γ t).val (χ t) (v t)) ha
    rw [← hDeck t] at haΓ
    obtain ⟨b,rfl⟩ := haΓ
    exact ⟨⟨b,(hMember t b).mpr ha⟩,rfl⟩

#print axioms exists_continuous_mixed_retwist_holonomy

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
