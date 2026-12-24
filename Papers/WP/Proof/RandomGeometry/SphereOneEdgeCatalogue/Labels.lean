import Papers.WP.Proof.RandomGeometry.SphereOneEdgeCatalogue.Flip
import Papers.WP.Proof.RandomGeometry.CutVolumeTransport

/-! Canonical two-cap representatives keep every original cusp label.
A distinguished ORIGINAL cusp removes the two-presentation ambiguity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace WP.V5.Stage1.SphereEdge
open Set WP.External WP.RandomGeometry
variable {n:ℕ}

/-- Literal marked two-cap cut, with ONE edge and its TWO formal sides. -/
abbrev capCut (S:Finset (Fin n)):MulticurveCutData n 1 where
  components:=2
  genus:=fun _=>0
  cuspVertex:=fun i=>if i∈S then 0 else 1
  edgeVertex:=fun p=>p.2

theorem capCut_connected (S:Finset (Fin n)):
    (capCut S).ConnectedWithin Finset.univ:=by
  refine ⟨Finset.univ_nonempty,?_⟩
  intro a ha b hb
  by_cases hab:a=b
  · subst b;exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    refine ⟨ha,hb,0,?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [capCut]

theorem capCut_cusps_zero (S:Finset (Fin n)):
    Fintype.card {i:Fin n//(capCut S).cuspVertex i=0}=S.card:=by
  have h(i:Fin n):(capCut S).cuspVertex i=0↔i∈S:=by
    by_cases hi:i∈S <;> simp [capCut,hi]
  calc
    _=Fintype.card {i:Fin n//i∈S}:=Fintype.card_congr (Equiv.subtypeEquivRight h)
    _=S.card:=by simp

theorem capCut_cusps_one (S:Finset (Fin n)):
    Fintype.card {i:Fin n//(capCut S).cuspVertex i=1}=(Finset.univ\S).card:=by
  simp [capCut,Finset.card_sdiff_of_subset (Finset.subset_univ S)]

theorem capCut_stable (S:Finset (Fin n))(hS:2≤S.card)(hSc:2≤(Finset.univ\S).card):
    ∀c,WP.Stable ((capCut S).genus c) ((capCut S).boundaryCount c):=by
  intro c
  rw [one_edge_boundaryCount (capCut S) (capCut_connected S) rfl c]
  fin_cases c
  · change WP.Stable 0 (Fintype.card {i:Fin n//(capCut S).cuspVertex i=(0:Fin 2)}+1)
    rw [capCut_cusps_zero]
    change 2<2*0+(S.card+1)
    omega
  · change WP.Stable 0 (Fintype.card {i:Fin n//(capCut S).cuspVertex i=(1:Fin 2)}+1)
    rw [capCut_cusps_one]
    change 2<2*0+((Finset.univ\S).card+1)
    omega

theorem capCut_euler (S:Finset (Fin n)):
    (∑c,(capCut S).genus c)+1+1=0+(capCut S).components:=by
  simp [capCut]

/-- The original cusp fibre of the chosen original cusp, not a fresh
unlabelled or numerically specified set. -/
def rootedLabels (D:MulticurveCutData n 1)(i0:Fin n):Finset (Fin n):=
  D.cuspSet {D.cuspVertex i0}

theorem mem_rootedLabels (D:MulticurveCutData n 1)(i0 i:Fin n):
    i∈rootedLabels D i0↔D.cuspVertex i=D.cuspVertex i0:=by
  simp only [rootedLabels,MulticurveCutData.cuspSet,Finset.mem_filter,
    Finset.mem_univ,true_and,Finset.mem_singleton]

def rootVertexEquiv (D:MulticurveCutData n 1)(i0:Fin n)(hQ:D.components=2):
    Fin D.components≃Fin 2:=
  (finCongr hQ).trans (Equiv.swap ((finCongr hQ) (D.cuspVertex i0)) 0)

theorem rootVertexEquiv_root (D:MulticurveCutData n 1)(i0:Fin n)(hQ:D.components=2):
    rootVertexEquiv D i0 hQ (D.cuspVertex i0)=0:=by
  simp [rootVertexEquiv]

/-- The WHOLE marked cut is identified, not merely its numeric genera
or a same-image claim. Edge flips are retained explicitly. -/
def sphere_cap_isomorphism (D:MulticurveCutData n 1)(i0:Fin n)
    (hc:D.ConnectedWithin Finset.univ)
    (he:(∑c,D.genus c)+1+1=0+D.components):
    D.Isomorphism (capCut (rootedLabels D i0)):=by
  let hQ: D.components=2:=(sphere_one_edge_genera D hc he).1
  let e:=rootVertexEquiv D i0 hQ
  have her:e (D.cuspVertex i0)=0:=rootVertexEquiv_root D i0 hQ
  have hh(i:Fin n):e (D.cuspVertex i)=0↔i∈rootedLabels D i0:=by
    rw [mem_rootedLabels,←her,e.injective.eq_iff]
  refine ⟨e,(fun _=>if e (D.edgeVertex (0,0))=0 then false else true),?_,?_,?_⟩
  · intro c
    exact ((sphere_one_edge_genera D hc he).2 c).symm
  · intro i
    change e (D.cuspVertex i)=(if i∈rootedLabels D i0 then 0 else 1)
    by_cases hi:i∈rootedLabels D i0
    · rw [ite_eq_left hi];exact (hh i).mpr hi
    · rw [ite_eq_right hi]
      have hn:e (D.cuspVertex i)≠0:=fun h=>hi ((hh i).mp h)
      omega
  · intro k j
    have hk:k=0:=Subsingleton.elim _ _
    subst k
    have hne:e (D.edgeVertex (0,0))≠e (D.edgeVertex (0,1)):=by
      intro h
      exact OneEdgeCut.endpoints_ne D hc hQ (e.injective h)
    have h0:e (D.edgeVertex (0,0))=0∨e (D.edgeVertex (0,0))=1:=by omega
    rcases h0 with h0|h0
    · have h1:e (D.edgeVertex (0,1))=1:=by omega
      fin_cases j <;> simp [capCut,h0,h1]
    · have h1:e (D.edgeVertex (0,1))=0:=by omega
      fin_cases j <;> simp [capCut,h0,h1]

/-- BOTH marked caps have at least two actual cusp labels. -/
theorem rootedLabels_stable (D:MulticurveCutData n 1)(i0:Fin n)
    (hc:D.ConnectedWithin Finset.univ)
    (he:(∑c,D.genus c)+1+1=0+D.components)
    (hs:∀c,WP.Stable (D.genus c) (D.boundaryCount c)):
    2≤(rootedLabels D i0).card ∧2≤(Finset.univ\rootedLabels D i0).card:=by
  have hc':=(sphere_cap_isomorphism D i0 hc he).stable hs
  have hz:=hc' 0
  have ho:=hc' 1
  rw [one_edge_boundaryCount _ (capCut_connected _) rfl,capCut_cusps_zero] at hz
  rw [one_edge_boundaryCount _ (capCut_connected _) rfl,capCut_cusps_one] at ho
  change 2<2*0+((rootedLabels D i0).card+1) at hz
  change 2<2*0+((Finset.univ\rootedLabels D i0).card+1) at ho
  omega

end WP.V5.Stage1.SphereEdge
