import Papers.WP.Proof.Local.SlotMatching.Inverses
import Papers.WP.Proof.Local.CutMatchingMultiplicity.Torsor

/-! The complete matching data are determined by the actual original
physical slot labels. No r!, loop count or vertex rigidity is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.SlotMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
variable {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)(p:SlotPattern k)

/-- A canonical source block determines its own opposite vertex for ANY
component genus/cusp data, before any probabilities or test functions. -/
theorem source_opposite_of_block (gen:Fin (Fintype.card (Vertex p))→ℕ)
    (cusps:Fin n→Fin (Fintype.card (Vertex p))) (b:Block p)(i:Fin k)(hi:i∈b.val) :
    oppositeVertex ((skeleton p).cutData gen cusps) (root p) (labData p gen cusps) i=outer p b := by
  let t:{i:Fin k //i∈p.externalSlots}:=⟨i,block_mem_external p b hi⟩
  exact (external_opposite p gen cusps t).trans
    (congrArg (outer p) (blockOf_eq_of_mem p t b hi))

/-- The COMPLETE vertex bijection, including every external block, is
recovered from original physical slot labels. -/
theorem matching_vertex_inverse_unique (M N:NominalMatching D c p)
    (hL:labOfMatching D c p M=labOfMatching D c p N) :
    M.2.2.2.val.vertexEquiv.symm=N.2.2.2.val.vertexEquiv.symm := by
  apply Equiv.ext
  intro v
  obtain ⟨w,rfl⟩:=(vertexLab p).surjective v
  cases w with
  | inl u=>
    cases u
    have hM:M.2.2.2.val.vertexEquiv.symm (root p)=c:=by
      apply M.2.2.2.val.vertexEquiv.injective
      exact (M.2.2.2.val.vertexEquiv.apply_symm_apply _).trans M.2.2.2.property.symm
    have hN:N.2.2.2.val.vertexEquiv.symm (root p)=c:=by
      apply N.2.2.2.val.vertexEquiv.injective
      exact (N.2.2.2.val.vertexEquiv.apply_symm_apply _).trans N.2.2.2.property.symm
    exact hM.trans hN.symm
  | inr b=>
    obtain ⟨i,hi⟩:=p.block_nonempty b.val b.property
    have hM:M.2.2.2.val.vertexEquiv.symm (outer p b)=
        oppositeVertex D c (labOfMatching D c p M) i:=by
      apply M.2.2.2.val.vertexEquiv.injective
      exact (M.2.2.2.val.vertexEquiv.apply_symm_apply _).trans
        ((labOfMatching_opposite D c p M i).trans
          (source_opposite_of_block p M.1 M.2.1 b i hi)).symm
    have hN:N.2.2.2.val.vertexEquiv.symm (outer p b)=
        oppositeVertex D c (labOfMatching D c p N) i:=by
      apply N.2.2.2.val.vertexEquiv.injective
      exact (N.2.2.2.val.vertexEquiv.apply_symm_apply _).trans
        ((labOfMatching_opposite D c p N i).trans
          (source_opposite_of_block p N.1 N.2.1 b i hi)).symm
    exact hM.trans ((congrArg (fun L:Fin k≃CarrierSide D c=>oppositeVertex D c L i) hL).trans hN.symm)

theorem matching_vertex_unique (M N:NominalMatching D c p)
    (hL:labOfMatching D c p M=labOfMatching D c p N) :
    M.2.2.2.val.vertexEquiv=N.2.2.2.val.vertexEquiv := by
  simpa only [Equiv.symm_symm] using congrArg Equiv.symm
    (matching_vertex_inverse_unique D c p M N hL)

theorem matching_genus_unique (M N:NominalMatching D c p)
    (hL:labOfMatching D c p M=labOfMatching D c p N) : M.1=N.1 := by
  funext v
  have hM:=M.2.2.2.val.genus_eq (M.2.2.2.val.vertexEquiv.symm v)
  have hN:=N.2.2.2.val.genus_eq (N.2.2.2.val.vertexEquiv.symm v)
  change M.1 (M.2.2.2.val.vertexEquiv (M.2.2.2.val.vertexEquiv.symm v))=
    D.genus (M.2.2.2.val.vertexEquiv.symm v) at hM
  change N.1 (N.2.2.2.val.vertexEquiv (N.2.2.2.val.vertexEquiv.symm v))=
    D.genus (N.2.2.2.val.vertexEquiv.symm v) at hN
  rw [Equiv.apply_symm_apply] at hM hN
  have hv:=congrArg (fun e:Fin (Fintype.card (Vertex p))≃Fin D.components=>e v)
    (matching_vertex_inverse_unique D c p M N hL)
  exact hM.trans ((congrArg D.genus hv).trans hN.symm)

theorem matching_cusps_unique (M N:NominalMatching D c p)
    (hL:labOfMatching D c p M=labOfMatching D c p N) : M.2.1=N.2.1 := by
  funext i
  have hM:=M.2.2.2.val.cusp_eq i
  have hN:=N.2.2.2.val.cusp_eq i
  change M.2.2.2.val.vertexEquiv (D.cuspVertex i)=M.2.1 i at hM
  change N.2.2.2.val.vertexEquiv (D.cuspVertex i)=N.2.1 i at hN
  have hv:=congrArg (fun e:Fin D.components≃Fin (Fintype.card (Vertex p))=>e (D.cuspVertex i))
    (matching_vertex_unique D c p M N hL)
  exact hM.symm.trans (hv.trans hN)

/-- The entire root/vertex/genus/cusp/edge/flip matching is uniquely
recovered from physical slots. The true star covers EVERY actual edge. -/
theorem labOfMatching_injective
    (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c) :
    Function.Injective (labOfMatching D c p) := by
  intro M N hL
  have hg:=matching_genus_unique D c p M N hL
  have hc:=matching_cusps_unique D c p M N hL
  have hv:=matching_vertex_unique D c p M N hL
  rcases M with ⟨gen,cusps,e,I,hr⟩
  rcases N with ⟨gen',cusps',e',I',hr'⟩
  change gen=gen' at hg
  cases hg
  change cusps=cusps' at hc
  cases hc
  have he:e=e':=by
    apply Equiv.ext
    intro f
    obtain ⟨b,hb⟩:=hStar f
    let q:CarrierSide D c:=⟨(f,b),hb⟩
    let L:=labOfMatching D c p ⟨gen,cusps,e,I,hr⟩
    let L':=labOfMatching D c p ⟨gen,cusps,e',I',hr'⟩
    let i:=L.symm q
    have h1:(L i).val=(f,b):=congrArg Subtype.val (L.apply_symm_apply q)
    have h2:(L' i).val=(f,b):=
      (congrArg Subtype.val (congrArg (fun T:Fin k≃CarrierSide D c=>T i) hL)).symm.trans h1
    have he1:=labOfMatching_edge D c p ⟨gen,cusps,e,I,hr⟩ i
    have he2:=labOfMatching_edge D c p ⟨gen,cusps,e',I',hr'⟩ i
    change e (L i).val.1=(labData p gen cusps i).val.1 at he1
    change e' (L' i).val.1=(labData p gen cusps i).val.1 at he2
    rw [h1] at he1
    rw [h2] at he2
    exact he1.trans he2.symm
  cases he
  have hf:I.flip=I'.flip:=by
    funext f
    obtain ⟨b,hb⟩:=hStar f
    let q:CarrierSide D c:=⟨(f,b),hb⟩
    let L:=labOfMatching D c p ⟨gen,cusps,e,I,hr⟩
    let L':=labOfMatching D c p ⟨gen,cusps,e,I',hr'⟩
    let i:=L.symm q
    have h1:(L i).val=(f,b):=congrArg Subtype.val (L.apply_symm_apply q)
    have h2:(L' i).val=(f,b):=
      (congrArg Subtype.val (congrArg (fun T:Fin k≃CarrierSide D c=>T i) hL)).symm.trans h1
    have he1:=labOfMatching_complete D c p ⟨gen,cusps,e,I,hr⟩ i
    have he2:=labOfMatching_complete D c p ⟨gen,cusps,e,I',hr'⟩ i
    change (e (L i).val.1,if I.flip (L i).val.1 then (L i).val.2.rev else (L i).val.2)=
      (labData p gen cusps i).val at he1
    change (e (L' i).val.1,if I'.flip (L' i).val.1 then (L' i).val.2.rev else (L' i).val.2)=
      (labData p gen cusps i).val at he2
    rw [h1] at he1
    rw [h2] at he2
    have hflip:(if I.flip f then b.rev else b)=(if I'.flip f then b.rev else b):=
      (congrArg Prod.snd he1).trans (congrArg Prod.snd he2).symm
    fin_cases b <;> cases ha:I.flip f <;> cases hb:I'.flip f <;> simp_all
  have hI:I=I':=WP.V5.CutMatching.isomorphism_ext I I' hv hf
  cases hI
  rfl

end WP.V5.SlotMatching
