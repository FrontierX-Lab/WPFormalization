import Papers.WP.Proof.Combinatorics.RootedClasses.Dipole

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.RootedClasses
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.CarrierCut

/-- The SOURCE large-genus threshold excludes the only nontrivial edgewise
vertex action. Both original genus vectors have the stated selected-root
genera and original Euler equality; no exterior genus ordering is assumed. -/
theorem source_root_vertices_fixed {r q n g : ℕ} (S : CutSkeleton r q)
    (hS : S.Connected) (U : Finset (Fin q)) (hU : U.Nonempty)
    (h a b : Fin q → ℕ) (ha : ∀ i∈U, a i=h i) (hb : ∀ i∈U, b i=h i)
    (hEuler : (∑ i, b i)+r+1=g+q)
    (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g)
    (sigma tau : Fin n → Fin q)
    (I : (S.cutData a sigma).Isomorphism (S.cutData b tau)) :
    ∀ c, I.vertexEquiv c=c := by
  let v : Equiv.Perm (Fin q) := I.vertexEquiv
  change ∀ c, v c=c
  by_contra hnot
  push Not at hnot
  have hconn : (S.cutData a sigma).ConnectedWithin Finset.univ := hS
  have htwo : q=2 := edgewise_nontrivial_components_two
    (S.cutData a sigma) hconn v I.flip I.edge_eq hnot
  have hnofix := edgewise_nontrivial_no_fixed
    (S.cutData a sigma) hconn v I.flip I.edge_eq hnot
  obtain ⟨u,hu⟩ := hU
  have hne : u≠v u := Ne.symm (hnofix u)
  have hcard : ({u,v u} : Finset (Fin q)).card=2 := by simp [hne]
  have hpair : (Finset.univ : Finset (Fin q))={u,v u} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp only [Finset.card_univ,Fintype.card_fin,hcard,htwo]
    exact le_rfl
  have hvu : b (v u)=h u := by
    have hgen := I.genus_eq u
    change b (v u)=a u at hgen
    exact hgen.trans (ha u hu)
  have hsum : (∑ i, b i)=2*h u := by
    rw [hpair,Finset.sum_pair hne,hb u hu,hvu]
    omega
  have hle : h u ≤ ∑ i∈U, h i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (h i)) hu
  have hbalance := genusDeficit_balance S hS U h
  rw [hsum] at hEuler
  omega

/-- Therefore the entire original genus and cusp assignments are recovered
from the actual original cut class, not from a chosen realization convention. -/
theorem source_root_assignments_eq {r q n g : ℕ} (S : CutSkeleton r q)
    (hS : S.Connected) (U : Finset (Fin q)) (hU : U.Nonempty)
    (h a b : Fin q → ℕ) (ha : ∀ i∈U, a i=h i) (hb : ∀ i∈U, b i=h i)
    (hEuler : (∑ i, b i)+r+1=g+q)
    (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g)
    (sigma tau : Fin n → Fin q)
    (I : (S.cutData a sigma).Isomorphism (S.cutData b tau)) :
    a=b ∧ sigma=tau := by
  have hv := source_root_vertices_fixed S hS U hU h a b ha hb hEuler hlarge sigma tau I
  constructor
  · funext c
    have hg := I.genus_eq c
    change b (I.vertexEquiv c)=a c at hg
    rw [hv c] at hg
    exact hg.symm
  · funext j
    exact (hv (sigma j)).symm.trans (I.cusp_eq j)

end WP.V5.Stage1.RootedClasses
