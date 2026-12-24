import Papers.WP.Proof.External.MulticurveCutIsomorphism

/-! Actual local readings on the two sides of an original cuff determine
one common whole-descriptor isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 440000

open Function

namespace WP.External.MulticurveCutData

variable {n r : ℕ} {D E : MulticurveCutData n r}

/-- Independent physical side labels that keep the original edge slot
determine exactly one reversal bit at each edge. The vertex and cusp
comparisons use the same original correspondence. -/
theorem exists_isomorphism_of_actual_halfside_readout
    (u : Fin D.components ≃ Fin E.components)
    (hGenus : ∀ c, E.genus (u c) = D.genus c)
    (hCusp : ∀ j, u (D.cuspVertex j) = E.cuspVertex j)
    (s : Fin r × Fin 2 → Fin r × Fin 2)
    (hEdge : ∀ e j, (s (e,j)).1 = e)
    (hDistinct : ∀ e, Injective (fun j => (s (e,j)).2))
    (hInc : ∀ e j, u (D.edgeVertex (e,j)) = E.edgeVertex (s (e,j))) :
    ∃ a : D.Isomorphism E, a.vertexEquiv = u ∧ ∀ e j, a.halfEdgeEquiv (e,j) = s (e,j) := by
  classical
  let ε (i : Fin r) : Bool := decide ((s (i,0)).2 = 1)
  have hFlip (i : Fin r) (j : Fin 2) : (s (i,j)).2 = if ε i then j.rev else j := by
    have hDiff : (s (i,0)).2 ≠ (s (i,1)).2 := fun h => (by decide : (0 : Fin 2) ≠ 1) (hDistinct i h)
    by_cases h : (s (i,0)).2 = 1
    · have h0 : (s (i,1)).2 = 0 := by omega
      fin_cases j
      · simp [ε,h]
      · simp [ε,h,h0]
    · have h0 : (s (i,0)).2 = 0 := by omega
      have h1 : (s (i,1)).2 = 1 := by omega
      fin_cases j
      · simp [ε,h0]
      · simp [ε,h,h1]
  have hSide (i : Fin r) (j : Fin 2) : s (i,j) = (i,if ε i then j.rev else j) :=
    Prod.ext (hEdge i j) (hFlip i j)
  let a : D.Isomorphism E :=
    ⟨u,ε,hGenus,hCusp,fun e j => (hInc e j).trans (congrArg E.edgeVertex (hSide e j))⟩
  exact ⟨a,rfl,fun e j => (hSide e j).symm⟩

end WP.External.MulticurveCutData
