import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Fintype.EquivFin

/-! A finite disjoint compact/preconnected cover has canonical topological
parts. The actual carrier boundary application introduces no chosen labels. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped Classical
namespace WP.V5.UnmarkedOrbital

lemma finite_piece_clopen {X:Type u} [TopologicalSpace X] [T2Space X] {m:ℕ}
    (W:Fin m→Set X) (hcompact:∀i,IsCompact (W i))
    (hdis:∀i j,i≠j→Disjoint (W i) (W j)) (i:Fin m) :
    IsClopen {x:⋃j,W j | x.val∈W i} := by
  let O:=⋃j∈Finset.univ.erase i,W j
  have hO:IsCompact O:=(Finset.univ.erase i).isCompact_biUnion (fun j _=>hcompact j)
  have hComp:({x:⋃j,W j |x.val∈W i}ᶜ)=Subtype.val ⁻¹' O:=by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩:=mem_iUnion.mp x.property
      have hji:j≠i:=by rintro rfl;exact hx hj
      exact mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩,hj⟩
    · intro hx hxi
      obtain ⟨j,hj,hxj⟩:=mem_iUnion₂.mp hx
      exact Set.disjoint_left.mp (hdis i j (Finset.mem_erase.mp hj).1.symm) hxi hxj
  have hClosed:IsClosed {x:⋃j,W j |x.val∈W i}:=
    (hcompact i).isClosed.preimage continuous_subtype_val
  have hClosedComp:IsClosed ({x:⋃j,W j |x.val∈W i}ᶜ):=by
    rw [hComp]
    exact hO.isClosed.preimage continuous_subtype_val
  exact ⟨hClosed,by simpa only [compl_compl] using hClosedComp.isOpen_compl⟩

lemma preconnected_in_piece {X:Type u} [TopologicalSpace X] [T2Space X] {m:ℕ}
    (W:Fin m→Set X) (hcompact:∀i,IsCompact (W i))
    (hdis:∀i j,i≠j→Disjoint (W i) (W j))
    (A:Set X) (ha:IsPreconnected A) (hsub:A⊆⋃j,W j)
    (i:Fin m) (hmeet:(A∩W i).Nonempty) : A⊆W i := by
  let :PreconnectedSpace A:=Subtype.preconnectedSpace ha
  let f:A→⋃j,W j:=fun x=>⟨x.val,hsub x.property⟩
  have hf:Continuous f:=continuous_subtype_val.subtype_mk _
  have hRange:IsPreconnected (range f):=isPreconnected_range hf
  obtain ⟨x,hx,hxi⟩:=hmeet
  have hmeet':(range f∩{p:⋃j,W j|p.val∈W i}).Nonempty:=
    ⟨f ⟨x,hx⟩,mem_range_self _,hxi⟩
  have hAll:=hRange.subset_isClopen (finite_piece_clopen W hcompact hdis i) hmeet'
  intro x hx
  exact hAll (mem_range_self (⟨x,hx⟩:A))

/-- A whole homeomorphism matching the total boundary sets matches their
complete individual connected pieces, including the empty boundary case. -/
theorem finite_parts_homeomorph {X:Type u} {Y:Type v}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {m n:ℕ} (W:Fin m→Set X) (V:Fin n→Set Y)
    (hW:∀i,IsCompact (W i)) (hV:∀j,IsCompact (V j))
    (hcW:∀i,IsPreconnected (W i)) (hcV:∀j,IsPreconnected (V j))
    (hnW:∀i,(W i).Nonempty) (hnV:∀j,(V j).Nonempty)
    (hdW:∀i j,i≠j→Disjoint (W i) (W j))
    (hdV:∀i j,i≠j→Disjoint (V i) (V j))
    (e:X≃ₜY) (htotal:e '' (⋃i,W i)=⋃j,V j) :
    ∃sigma:Fin m≃Fin n,∀i,e '' W i=V (sigma i) := by
  have hForward (i:Fin m):e '' W i⊆⋃j,V j:=by
    intro y hy
    rw [←htotal]
    obtain ⟨x,hx,rfl⟩:=hy
    exact ⟨x,mem_iUnion_of_mem i hx,rfl⟩
  have hBackward (j:Fin n):e.symm '' V j⊆⋃i,W i:=by
    rintro x ⟨y,hy,rfl⟩
    have hyU:y∈e '' (⋃i,W i):=htotal.symm ▸ mem_iUnion_of_mem j hy
    obtain ⟨z,hz,rfl⟩:=hyU
    simpa only [e.symm_apply_apply] using hz
  have hMatch (i:Fin m):∃j,e '' W i=V j:=by
    obtain ⟨x,hx⟩:=hnW i
    obtain ⟨j,hj⟩:=mem_iUnion.mp (hForward i ⟨x,hx,rfl⟩)
    have hLeft:e '' W i⊆V j:=preconnected_in_piece V hV hdV _
      ((hcW i).image e e.continuous.continuousOn) (hForward i) j ⟨e x,⟨x,hx,rfl⟩,hj⟩
    have hRight:e.symm '' V j⊆W i:=preconnected_in_piece W hW hdW _
      ((hcV j).image e.symm e.symm.continuous.continuousOn) (hBackward j) i
      ⟨x,⟨e x,hj,e.symm_apply_apply x⟩,hx⟩
    refine ⟨j,Subset.antisymm hLeft ?_⟩
    intro y hy
    exact ⟨e.symm y,hRight ⟨y,hy,rfl⟩,e.apply_symm_apply y⟩
  choose sigma hSigma using hMatch
  have hinj:Function.Injective sigma:=by
    intro i j hij
    by_contra hne
    obtain ⟨x,hx⟩:=hnW i
    have hxj:x∈W j:=by
      have he:e x∈e '' W j:=by
        rw [hSigma j,←hij,←hSigma i]
        exact ⟨x,hx,rfl⟩
      obtain ⟨z,hz,hzx⟩:=he
      exact e.injective hzx ▸ hz
    exact Set.disjoint_left.mp (hdW i j hne) hx hxj
  have hsurj:Function.Surjective sigma:=by
    intro j
    obtain ⟨y,hy⟩:=hnV j
    have hyU:y∈e '' (⋃i,W i):=htotal.symm ▸ mem_iUnion_of_mem j hy
    obtain ⟨x,hx,hxy⟩:=hyU
    obtain ⟨i,hxi⟩:=mem_iUnion.mp hx
    refine ⟨i,?_⟩
    by_contra hne
    have hyi:y∈V (sigma i):=hSigma i ▸ ⟨x,hxi,hxy⟩
    exact Set.disjoint_left.mp (hdV (sigma i) j hne) hyi hy
  exact ⟨Equiv.ofBijective sigma ⟨hinj,hsurj⟩,hSigma⟩

end WP.V5.UnmarkedOrbital
