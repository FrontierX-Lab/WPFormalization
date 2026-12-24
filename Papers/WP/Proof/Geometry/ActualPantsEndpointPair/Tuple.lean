import Papers.WP.Proof.Geometry.ActualPantsEndpointPair.Factory
import Papers.WP.Proof.Local.TupleAnnular.ShortWordBounds

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsEndpointPair
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular

lemma based_displacement_change_point_psl (g:PSL2) (p q:ℍ) :
    dist p (g • p)≤2*dist p q+dist q (g • q) := by
  have ht:=dist_triangle p q (g • p)
  have hu:=dist_triangle q (g • q) (g • p)
  have he:dist (g • q) (g • p)=dist p q:=
    ((isometry_smul ℍ g).dist_eq q p).trans (dist_comm q p)
  rw [he] at hu
  linarith

/-- Exact original four-entry tuple, with repeated entries allowed.
The two complete generating subgroups form their literal join; moving the
second endpoint across the short connector costs at most twice its length.
No injectivity of four names or equality with graph monodromy is asserted. -/
theorem two_endpoint_pairs_form_short_join (H0 H1:Subgroup PSL2)
    (u0 u1 v0 v1:PSL2)
    (hu:Subgroup.closure ({u0,u1}:Set PSL2)=H0)
    (hv:Subgroup.closure ({v0,v1}:Set PSL2)=H1)
    (p q:ℍ) (K ell:ℝ) (hell:dist p q≤ell)
    (hU:∀g∈({u0,u1}:Set PSL2),dist p (g • p)≤K)
    (hV:∀g∈({v0,v1}:Set PSL2),dist q (g • q)≤K)
    (hn:¬IsCyclic H0) :
    ∃a:Fin 4→PSL2,a=![u0,u1,v0,v1] ∧ tupleGeneratedGroup a=H0⊔H1 ∧
      (¬IsCyclic (tupleGeneratedGroup a)) ∧
      (∀i,a i∈H0 ∨ a i∈H1) ∧
      ∀i,dist p (a i • p)≤K+2*ell := by
  let a:Fin 4→PSL2:=![u0,u1,v0,v1]
  have hLetter (g:PSL2)(hg:g∈({u0,u1}:Set PSL2)):
      g∈tupleGeneratedGroup a := by
    rcases hg with rfl|rfl
    · exact tuple_atom_mem a (0:Fin 4)
    · exact tuple_atom_mem a (1:Fin 4)
  have hOther (g:PSL2)(hg:g∈({v0,v1}:Set PSL2)):
      g∈tupleGeneratedGroup a := by
    rcases hg with rfl|rfl
    · exact tuple_atom_mem a (2:Fin 4)
    · exact tuple_atom_mem a (3:Fin 4)
  have hLo:H0⊔H1≤tupleGeneratedGroup a:=by
    apply sup_le
    · rw [←hu]
      exact (Subgroup.closure_le _).mpr hLetter
    · rw [←hv]
      exact (Subgroup.closure_le _).mpr hOther
  have hUmem (g:PSL2)(hg:g∈({u0,u1}:Set PSL2)):g∈H0:=
    hu ▸ Subgroup.subset_closure hg
  have hVmem (g:PSL2)(hg:g∈({v0,v1}:Set PSL2)):g∈H1:=
    hv ▸ Subgroup.subset_closure hg
  have hEach:∀i,a i∈H0 ∨ a i∈H1 := by
    intro i
    fin_cases i
    · exact Or.inl (hUmem u0 (Or.inl rfl))
    · exact Or.inl (hUmem u1 (Or.inr rfl))
    · exact Or.inr (hVmem v0 (Or.inl rfl))
    · exact Or.inr (hVmem v1 (Or.inr rfl))
  have hHi:tupleGeneratedGroup a≤H0⊔H1:=tupleGeneratedGroup_le a _ (by
    intro i
    rcases hEach i with hi|hi
    · exact (le_sup_left:H0≤H0⊔H1) hi
    · exact (le_sup_right:H1≤H0⊔H1) hi)
  have hnon:¬IsCyclic (tupleGeneratedGroup a) := by
    intro hc
    let _:=hc
    exact hn (Subgroup.isCyclic_of_le (le_sup_left.trans hLo))
  have he:0≤ell:=dist_nonneg.trans hell
  have hVB (g:PSL2)(hg:g∈({v0,v1}:Set PSL2)):dist p (g • p)≤K+2*ell := by
    have h:=based_displacement_change_point_psl g p q
    have hb:=hV g hg
    linarith
  refine ⟨a,rfl,le_antisymm hHi hLo,hnon,hEach,?_⟩
  intro i
  fin_cases i
  · exact (hU u0 (Or.inl rfl)).trans (by linarith)
  · exact (hU u1 (Or.inr rfl)).trans (by linarith)
  · exact hVB v0 (Or.inl rfl)
  · exact hVB v1 (Or.inr rfl)

end WP.V5.Stage1.PantsEndpointPair
