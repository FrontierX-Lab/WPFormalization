import Papers.WP.Proof.Geometry.ActualSphereSimplePairs.Coordinates

/-! Canonical WHOLE sphere path, with the two original edge labels.
No cusp-root convention, quotient by edge exchange, or weak side tag is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace WP.V5.SphereSimple
open WP.External
variable {n : ℕ}

abbrev pathCut (q : Fin n → Fin 3) : MulticurveCutData n 2 where
  components := 3
  genus := fun _ => 0
  cuspVertex := q
  edgeVertex := fun p => if p.2=0 then 0 else p.1.succ

theorem pathCut_connected (q : Fin n → Fin 3) :
    (pathCut q).ConnectedWithin Finset.univ := by
  have hr (c : Fin 3) : Relation.ReflTransGen
      ((pathCut q).AdjacentWithin Finset.univ) 0 c := by
    refine Fin.cases (Relation.ReflTransGen.refl) (fun i => ?_) c
    exact Relation.ReflTransGen.single ⟨Finset.mem_univ _,Finset.mem_univ _,i,
      Or.inl ⟨by simp [pathCut],by simp [pathCut]⟩⟩
  have hl (c : Fin 3) : Relation.ReflTransGen
      ((pathCut q).AdjacentWithin Finset.univ) c 0 := by
    refine Fin.cases (Relation.ReflTransGen.refl) (fun i => ?_) c
    exact Relation.ReflTransGen.single ⟨Finset.mem_univ _,Finset.mem_univ _,i,
      Or.inr ⟨by simp [pathCut],by simp [pathCut]⟩⟩
  exact ⟨Finset.univ_nonempty,fun a _ b _ => (hl a).trans (hr b)⟩

theorem pathCut_euler (q : Fin n → Fin 3) :
    (∑ c, (pathCut q).genus c)+2+1=0+(pathCut q).components := by simp [pathCut]

theorem path_flip_false (v : Equiv.Perm (Fin 3)) (b : Fin 2 → Bool)
    (hedge : ∀ e j, v (if j=(0 : Fin 2) then 0 else e.succ) =
      if (if b e then j.rev else j)=0 then 0 else e.succ) : b = fun _ => false := by
  have h0 := hedge 0 0
  have h1 := hedge 1 0
  funext e
  fin_cases e
  · cases hb0 : b 0 <;> cases hb1 : b 1 <;> simp_all
  · cases hb0 : b 0 <;> cases hb1 : b 1 <;> simp_all

theorem path_isomorphism_vertices (q q' : Fin n → Fin 3)
    (I : (pathCut q).Isomorphism (pathCut q')) : ∀ c, I.vertexEquiv c=c := by
  have hb : I.flip = fun _ => false := path_flip_false I.vertexEquiv I.flip I.edge_eq
  intro c
  have h0 := I.edge_eq 0 0
  have h1 := I.edge_eq 0 1
  have h2 := I.edge_eq 1 1
  fin_cases c
  · simpa [pathCut,hb] using h0
  · simpa [pathCut,hb] using h1
  · simpa [pathCut,hb] using h2

theorem path_isomorphism_cusps (q q' : Fin n → Fin 3)
    (I : (pathCut q).Isomorphism (pathCut q')) : q=q' := by
  funext j
  have h := I.cusp_eq j
  change I.vertexEquiv (q j)=q' j at h
  rw [path_isomorphism_vertices q q' I] at h
  exact h

variable (D : MulticurveCutData n 2) (hc : D.ConnectedWithin Finset.univ)
  (he : (∑ c, D.genus c)+2+1=0+D.components)

def pathLabels : Fin n → Fin 3 := fun j => (starVertexEquiv D hc he).symm (D.cuspVertex j)

def sphere_path_isomorphism : D.Isomorphism (pathCut (pathLabels D hc he)) := by
  let v := (starVertexEquiv D hc he).symm
  refine ⟨v,(fun e => if middleSide D hc he e=0 then false else true),?_,?_,?_⟩
  · intro c
    exact ((sphere_two_edge_genera D hc he).2 c).symm
  · intro j
    rfl
  · intro e j
    have hm : v (middle D hc he)=0 := (starVertexEquiv D hc he).symm_apply_apply 0
    have hl : v (leaf D hc he e)=e.succ := (starVertexEquiv D hc he).symm_apply_apply e.succ
    by_cases hs : middleSide D hc he e=0
    · have h0 : D.edgeVertex (e,0)=middle D hc he := by
        simpa only [hs] using middleSide_spec D hc he e
      have h1 : D.edgeVertex (e,1)=leaf D hc he e := by
        change D.edgeVertex (e,1)=D.edgeVertex (e,(middleSide D hc he e).rev)
        rw [hs]
        rfl
      fin_cases j <;> simp [pathCut,hs,h0,h1] <;> first | exact hm | exact hl
    · have hs1 : middleSide D hc he e=1 := by omega
      have h1 : D.edgeVertex (e,1)=middle D hc he := by
        simpa only [hs1] using middleSide_spec D hc he e
      have h0 : D.edgeVertex (e,0)=leaf D hc he e := by
        change D.edgeVertex (e,0)=D.edgeVertex (e,(middleSide D hc he e).rev)
        rw [hs1]
        rfl
      fin_cases j <;> simp [pathCut,hs,h0,h1] <;> first | exact hm | exact hl

end WP.V5.SphereSimple
