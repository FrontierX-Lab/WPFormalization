import Papers.WP.Proof.External.MulticurveCutData

/-! The original finite cut incidence, with literal oriented edge walks.
No graph energy, path estimate or spectral comparison is a data field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CutTreeContraction
open Finset
variable {n r:ℕ}

abbrev CutStep (r:ℕ):=Fin r×Bool

def stepSource (D:WP.External.MulticurveCutData n r)(e:CutStep r):Fin D.components:=
  D.edgeVertex (e.1,if e.2 then 1 else 0)
def stepTarget (D:WP.External.MulticurveCutData n r)(e:CutStep r):Fin D.components:=
  D.edgeVertex (e.1,if e.2 then 0 else 1)

/-- Consecutive actual edge endpoints, including the chosen start and end.
This nonrecursive predicate uses the existing total List.IsChain. -/
def IsCutPath (D:WP.External.MulticurveCutData n r)
    (s t:Fin D.components)(p:List (CutStep r)):Prop:=
  List.IsChain (fun x y:Fin D.components×Fin D.components=>x.2=y.1)
    ((s,s)::(p.map (fun e=>(stepSource D e,stepTarget D e)))++[(t,t)])

lemma isCutPath_nil (D:WP.External.MulticurveCutData n r)(s t:Fin D.components):
    IsCutPath D s t []↔s=t:=by
  simp [IsCutPath,List.isChain_cons_cons]

lemma isCutPath_cons (D:WP.External.MulticurveCutData n r)(s t:Fin D.components)
    (e:CutStep r)(p:List (CutStep r)):
    IsCutPath D s t (e::p)↔s=stepSource D e ∧ IsCutPath D (stepTarget D e) t p:=by
  cases p <;> simp [IsCutPath,List.isChain_cons_cons]

def edgeJump (D:WP.External.MulticurveCutData n r)(a:Fin D.components→ℝ)(e:Fin r):ℝ:=
  a (D.edgeVertex (e,1))-a (D.edgeVertex (e,0))

def orientedJump (D:WP.External.MulticurveCutData n r)(a:Fin D.components→ℝ)
    (e:CutStep r):ℝ:=a (stepTarget D e)-a (stepSource D e)

lemma orientedJump_sq (D:WP.External.MulticurveCutData n r)(a:Fin D.components→ℝ)
    (e:CutStep r):orientedJump D a e^2=edgeJump D a e.1^2:=by
  rcases e with ⟨e,b⟩
  cases b
  · rfl
  · dsimp [orientedJump,stepTarget,stepSource,edgeJump]
    ring

/-- Exact telescoping along the original edge endpoints. -/
lemma cut_path_telescopes (D:WP.External.MulticurveCutData n r)(a:Fin D.components→ℝ)
    {s t:Fin D.components}{p:List (CutStep r)}(hp:IsCutPath D s t p):
    (p.map (orientedJump D a)).sum=a t-a s:=by
  induction p generalizing s with
  | nil=>
    have h:=isCutPath_nil D s t |>.mp hp
    simp [h]
  | cons e p ih=>
    obtain ⟨hs,hrest⟩:=(isCutPath_cons D s t e p).mp hp
    subst s
    rw [List.map_cons,List.sum_cons,ih hrest]
    unfold orientedJump
    ring

/-- A simple edge path of length at most K has precisely the physical
Cauchy--Schwarz path budget. The empty path/K=0 case is included. -/
theorem cut_path_squared_budget (D:WP.External.MulticurveCutData n r)
    (a:Fin D.components→ℝ){s t:Fin D.components}{p:List (CutStep r)}
    (hp:IsCutPath D s t p)(hnd:(p.map Prod.fst).Nodup)(K:ℝ)(hK:(p.length:ℝ)≤K):
    (a t-a s)^2≤K*∑e∈(p.map Prod.fst).toFinset,edgeJump D a e^2:=by
  have hpn:p.Nodup:=List.Nodup.of_map Prod.fst hnd
  have hs:(∑e∈p.toFinset,orientedJump D a e)^2≤
      (p.toFinset.card:ℝ)*∑e∈p.toFinset,orientedJump D a e^2:=sq_sum_le_card_mul_sum_sq
  have hsum:∑e∈p.toFinset,orientedJump D a e=a t-a s:=by
    rw [List.sum_toFinset _ hpn,cut_path_telescopes D a hp]
  have hsquare:∑e∈p.toFinset,orientedJump D a e^2=
      ∑e∈(p.map Prod.fst).toFinset,edgeJump D a e^2:=by
    rw [List.sum_toFinset _ hpn,List.sum_toFinset _ hnd,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    exact orientedJump_sq D a e
  rw [hsum,hsquare] at hs
  have hcard:(p.toFinset.card:ℝ)≤K:=by
    rw [List.toFinset_card_of_nodup hpn]
    exact hK
  exact hs.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun e _=>sq_nonneg _))

end WP.V5.Stage1.CutTreeContraction
