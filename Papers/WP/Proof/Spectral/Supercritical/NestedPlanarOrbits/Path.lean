import Papers.WP.Proof.Combinatorics.RootedClasses.Kernel
import Papers.WP.Proof.Spectral.Supercritical.NestedPlanar.Coefficients

/-! The literal three-vertex path for the original nested two-waist pair.
Edges are outer then inner; vertices are genus-g root, middle, inner cap.
Both formal incidences and every labelled cusp remain in the cut data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.NestedPlanarOrbits
open WP.External WP.Critical Finset
open scoped Classical

def pathSkeleton:CutSkeleton 2 3 where
  edgeVertex p:=⟨p.1.val+p.2.val,by have h:=p.1.isLt;have h':=p.2.isLt;omega⟩

def planarVertices:Finset (Fin 3):={1,2}

def rootGenus (g:ℕ):Fin 3→ℕ:=![g,0,0]

def cuspNumbers (n a b:ℕ):Fin 3→ℕ:=![n-a-b,a,b]

lemma path_edge (e:Fin 2)(j:Fin 2):
    pathSkeleton.emptyCuspData.edgeVertex (e,j)=(⟨e.val+j.val,by omega⟩:Fin 3):=rfl

lemma path_degree (i:Fin 3):pathSkeleton.degree i=(![1,2,1]:Fin 3→ℕ) i:=by
  change Fintype.card {e:Fin 2×Fin 2 //pathSkeleton.edgeVertex e=i}=(![1,2,1]:Fin 3→ℕ) i
  rw [Fintype.card_subtype,Finset.card_filter,←Finset.univ_product_univ,Finset.sum_product]
  simp only [Fin.sum_univ_two]
  dsimp only [pathSkeleton]
  simp only [Fin.ext_iff]
  fin_cases i <;> norm_num


lemma path_connected:pathSkeleton.Connected:=by
  have h01:pathSkeleton.emptyCuspData.AdjacentWithin univ (0:Fin 3) (1:Fin 3):=by
    refine ⟨mem_univ _,mem_univ _,(0:Fin 2),Or.inl ?_⟩
    constructor <;> rfl
  have h10:pathSkeleton.emptyCuspData.AdjacentWithin univ (1:Fin 3) (0:Fin 3):=by
    refine ⟨mem_univ _,mem_univ _,(0:Fin 2),Or.inr ?_⟩
    constructor <;> rfl
  have h12:pathSkeleton.emptyCuspData.AdjacentWithin univ (1:Fin 3) (2:Fin 3):=by
    refine ⟨mem_univ _,mem_univ _,(1:Fin 2),Or.inl ?_⟩
    constructor <;> rfl
  have h21:pathSkeleton.emptyCuspData.AdjacentWithin univ (2:Fin 3) (1:Fin 3):=by
    refine ⟨mem_univ _,mem_univ _,(1:Fin 2),Or.inr ?_⟩
    constructor <;> rfl
  refine ⟨⟨(0:Fin 3),mem_univ _⟩,?_⟩
  intro a _ b _
  fin_cases a <;> fin_cases b
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact (Relation.ReflTransGen.single h01).trans (Relation.ReflTransGen.single h12)
  · exact Relation.ReflTransGen.single h10
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h12
  · exact (Relation.ReflTransGen.single h21).trans (Relation.ReflTransGen.single h10)
  · exact Relation.ReflTransGen.single h21
  · exact Relation.ReflTransGen.refl

lemma genus_determined {g:ℕ}(a:Fin 3→ℕ)
    (hr:∀i∈planarVertices,a i=0)(he:(∑i,a i)+2+1=g+3):a=rootGenus g:=by
  have h1:a 1=0:=hr 1 (by simp [planarVertices])
  have h2:a 2=0:=hr 2 (by simp [planarVertices])
  have h0:a 0=g:=by simpa [Fin.sum_univ_succ,h1,h2] using he
  funext i
  fin_cases i <;> simp [rootGenus,h0,h1,h2]

lemma cusp_histogram_determined {n a b:ℕ}(sigma:Fin n→Fin 3)
    (h1:cutCuspHistogram sigma 1=a)(h2:cutCuspHistogram sigma 2=b):
    ∀i,cutCuspHistogram sigma i=cuspNumbers n a b i:=by
  have hh:=cutCuspHistogram_sum sigma
  have h0:cutCuspHistogram sigma 0=n-a-b:=by
    rw [Fin.sum_univ_three] at hh
    omega
  intro i
  fin_cases i <;> simp [cuspNumbers,h0,h1,h2]

end WP.V5.Stage1.NestedPlanarOrbits
